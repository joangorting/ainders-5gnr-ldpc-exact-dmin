#include <errno.h>
/*
 * Independent C11 Bitset-Syndrome Exact Lower-Bound Prover (Prover B2)
 * for 3GPP TS 38.212 BG1 & BG2 Quasi-Cyclic LDPC Codes.
 *
 * Completely independent codebase, data structures (64-bit bitset syndromes,
 * fixed arrays, zero hash tables), and branching heuristic (lowest-set-bit
 * unsatisfied check via __builtin_ctzll) relative to Prover A (C++17 MRV).
 *
 * Soundness & Thread-Safety Guarantees:
 *   - Complete superset continuation upon zero core syndrome when layers > 4
 *     (unless an explicit verified --d-core lower bound satisfies k + d_core > W).
 *   - C11 <stdatomic.h> stop flag and completed-branch accounting; all pthread
 *     operations are checked; UNSAT requires completed_branches == expected_branches.
 *   - SAT searches NEVER fabricate a proved lower bound (proved_lb = null).
 *   - Full code definition (bg, ls, Z, layers, mode, subcols, d_core_assumption)
 *     is serialized in every JSON receipt. Unknown CLI flags are rejected.
 *
 * Author: Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark
 * License: MIT
 */

#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_Z 384
#define MAX_BLOCKS 26
#define MAX_VARS (MAX_BLOCKS * MAX_Z)
#define MAX_CORE_CHECKS (4 * MAX_Z)
#define MAX_WORDS ((MAX_CORE_CHECKS + 63) / 64)
#define MAX_VDEG 8
#define MAX_CDEG 32
#define MAX_SOL 64

typedef struct {
    int bg;
    int ls;
    int Z;
    int layers;
    int num_blocks;
    int n_vars;
    int m_core;
    int m_ext;
    int n_words;
    int block_ids[MAX_BLOCKS];
    int vdeg_core[MAX_VARS];
    int v2c_core[MAX_VARS][MAX_VDEG];
    int vdeg_ext[MAX_VARS];
    int v2c_ext[MAX_VARS][MAX_VDEG];
    int cdeg[MAX_CORE_CHECKS];
    int c2v[MAX_CORE_CHECKS][MAX_CDEG];
} BitsetCode;

static const char *compiler_id(void) {
#if defined(__apple_build_version__)
    return "apple-clang";
#elif defined(__clang__)
    return "llvm-clang";
#elif defined(__GNUC__)
    return "gcc";
#else
    return "unknown-c-compiler";
#endif
}

static int load_code(BitsetCode *C, const char *csv_path, int bg, int ls, int Z,
                     int layers, const int *subcols, int nsub) {
    memset(C, 0, sizeof(*C));
    C->bg = bg;
    C->ls = ls;
    C->Z = Z;
    C->layers = layers;
    int k_b = (bg == 1) ? 22 : 10;
    int n_core = k_b + 4;
    if (Z <= 0 || Z > MAX_Z || layers < 4 || layers > 8 || ls < 0 || ls > 7) return -1;

    int col_to_lb[68];
    for (int i = 0; i < 68; ++i) col_to_lb[i] = -1;
    if (nsub > 0) {
        if (nsub > MAX_BLOCKS) return -2;
        C->num_blocks = nsub;
        for (int i = 0; i < nsub; ++i) {
            if (subcols[i] < 0 || subcols[i] >= n_core || col_to_lb[subcols[i]] >= 0) return -3;
            C->block_ids[i] = subcols[i];
            col_to_lb[subcols[i]] = i;
        }
    } else {
        C->num_blocks = n_core;
        for (int i = 0; i < n_core; ++i) {
            C->block_ids[i] = i;
            col_to_lb[i] = i;
        }
    }

    C->n_vars = C->num_blocks * Z;
    C->m_core = 4 * Z;
    C->m_ext = (layers - 4) * Z;
    C->n_words = (C->m_core + 63) / 64;

    FILE *f = fopen(csv_path, "r");
    if (!f) return -4;
    char line[512];
    if (!fgets(line, sizeof(line), f)) { fclose(f); return -5; }
    while (fgets(line, sizeof(line), f)) {
        int vals[10], n = 0;
        char *p = line;
        while (*p && n < 10) {
            char *end = NULL;
            long v = strtol(p, &end, 10);
            if (end == p) break;
            vals[n++] = (int)v;
            p = end;
            while (*p == ',' || *p == ' ' || *p == '\t') ++p;
        }
        if (n < 10) continue;
        int r = vals[0], c = vals[1];
        if (r >= layers || c >= n_core) continue;
        int lb = col_to_lb[c];
        if (lb < 0) continue;
        int sh = vals[2 + ls] % Z;
        if (sh < 0) sh += Z;
        if (r < 4) {
            for (int t = 0; t < Z; ++t) {
                int cid = r * Z + t;
                int vid = lb * Z + ((t + sh) % Z);
                if (C->vdeg_core[vid] >= MAX_VDEG || C->cdeg[cid] >= MAX_CDEG) { fclose(f); return -6; }
                C->v2c_core[vid][C->vdeg_core[vid]++] = cid;
                C->c2v[cid][C->cdeg[cid]++] = vid;
            }
        } else {
            int er = r - 4;
            for (int t = 0; t < Z; ++t) {
                int eid = er * Z + t;
                int vid = lb * Z + ((t + sh) % Z);
                if (C->vdeg_ext[vid] >= MAX_VDEG) { fclose(f); return -7; }
                C->v2c_ext[vid][C->vdeg_ext[vid]++] = eid;
            }
        }
    }
    fclose(f);
    return 0;
}

typedef struct {
    const BitsetCode *C;
    int W;
    int d_core_lb;
    int min_lb;
    int max_dc;
    int max_de;
    uint64_t syn[MAX_WORDS];
    int n_unsat;
    uint8_t ext_syn[4 * MAX_Z];
    int n_ext;
    uint8_t used[MAX_VARS];
    int blk_stack[MAX_VARS];
    int blk_top;
    int sol[MAX_SOL];
    int sol_len;
    uint64_t nodes;
    int found;
    int found_len;
    int found_total_wt;
    int found_sol[MAX_SOL];
    atomic_int *stop_flag;
} WorkerState;

static inline void toggle_v(WorkerState *S, int v) {
    const BitsetCode *C = S->C;
    int dc = C->vdeg_core[v];
    for (int k = 0; k < dc; ++k) {
        int cid = C->v2c_core[v][k];
        uint64_t mask = 1ULL << (cid & 63);
        int w = cid >> 6;
        if (S->syn[w] & mask) { S->syn[w] ^= mask; S->n_unsat--; }
        else { S->syn[w] |= mask; S->n_unsat++; }
    }
    int de = C->vdeg_ext[v];
    for (int k = 0; k < de; ++k) {
        int eid = C->v2c_ext[v][k];
        if (S->ext_syn[eid]) { S->ext_syn[eid] = 0; S->n_ext--; }
        else { S->ext_syn[eid] = 1; S->n_ext++; }
    }
}

static inline int lb_total_wt(const WorkerState *S) {
    if (S->n_unsat == 0) return S->sol_len + S->n_ext;
    if (S->max_dc == 0) return 1000000;
    int rmin = (S->n_unsat + S->max_dc - 1) / S->max_dc;
    if (S->C->m_ext == 0 || S->n_ext == 0) return S->sol_len + rmin;
    if (S->max_de == 0) return S->sol_len + rmin + S->n_ext;
    int best = rmin + (S->n_ext > rmin * S->max_de ? S->n_ext - rmin * S->max_de : 0);
    int r2 = S->n_ext / S->max_de;
    if (r2 < rmin) r2 = rmin;
    int v2 = r2 + (S->n_ext > r2 * S->max_de ? S->n_ext - r2 * S->max_de : 0);
    if (v2 < best) best = v2;
    int r3 = (S->n_ext + S->max_de - 1) / S->max_de;
    if (r3 < rmin) r3 = rmin;
    int v3 = r3 + (S->n_ext > r3 * S->max_de ? S->n_ext - r3 * S->max_de : 0);
    if (v3 < best) best = v3;
    return S->sol_len + best;
}

static int dfs_bitset(WorkerState *S) {
    if ((++S->nodes & 65535ULL) == 0 && atomic_load_explicit(S->stop_flag, memory_order_relaxed)) return 0;
    if (S->n_unsat == 0) {
        if (S->sol_len + S->n_ext <= S->W) {
            S->found = 1;
            S->found_len = S->sol_len;
            S->found_total_wt = S->sol_len + S->n_ext;
            memcpy(S->found_sol, S->sol, (size_t)S->sol_len * sizeof(int));
            return 1;
        }
        if (S->sol_len >= S->W) return 0;
        if (S->d_core_lb > 0 && S->sol_len + S->d_core_lb > S->W) return 0;
        int min_vid = S->min_lb * S->C->Z;
        int start_top = S->blk_top;
        for (int u = min_vid; u < S->C->n_vars; ++u) {
            if (S->used[u]) continue;
            S->used[u] = 1;
            S->sol[S->sol_len++] = u;
            toggle_v(S, u);
            int hit = dfs_bitset(S);
            toggle_v(S, u);
            S->sol_len--;
            if (hit) {
                S->used[u] = 0;
                while (S->blk_top > start_top) S->used[S->blk_stack[--S->blk_top]] = 0;
                return 1;
            }
            S->blk_stack[S->blk_top++] = u;
            if (atomic_load_explicit(S->stop_flag, memory_order_relaxed)) {
                while (S->blk_top > start_top) S->used[S->blk_stack[--S->blk_top]] = 0;
                return 0;
            }
        }
        while (S->blk_top > start_top) S->used[S->blk_stack[--S->blk_top]] = 0;
        return 0;
    }
    if (lb_total_wt(S) > S->W) return 0;
    int rem = S->W - S->sol_len;
    if (rem <= 0) return 0;

    int cid = -1;
    for (int w = 0; w < S->C->n_words; ++w) {
        if (S->syn[w]) {
            cid = (w << 6) + __builtin_ctzll(S->syn[w]);
            break;
        }
    }
    if (cid < 0) return 0;

    int min_vid = S->min_lb * S->C->Z;
    int deg = S->C->cdeg[cid];
    for (int i = 0; i < deg; ++i) {
        int v = S->C->c2v[cid][i];
        if (v < min_vid || S->used[v]) continue;
        S->used[v] = 1;
        S->sol[S->sol_len++] = v;
        toggle_v(S, v);
        if (dfs_bitset(S)) return 1;
        toggle_v(S, v);
        S->sol_len--;
        S->used[v] = 0;
        if (atomic_load_explicit(S->stop_flag, memory_order_relaxed)) return 0;
    }
    return 0;
}

typedef struct {
    const BitsetCode *C;
    int W;
    int d_core_lb;
    atomic_int *next_b0;
    atomic_int *completed_b0;
    atomic_int *stop_flag;
    uint64_t *nodes_per_b0;
    int found;
    int found_len;
    int found_total_wt;
    int found_sol[MAX_SOL];
} ThreadArg;

static void *thread_fn(void *argp) {
    ThreadArg *A = (ThreadArg *)argp;
    WorkerState *S = (WorkerState *)calloc(1, sizeof(WorkerState));
    if (!S) return NULL;
    S->C = A->C;
    S->W = A->W;
    S->d_core_lb = A->d_core_lb;
    S->stop_flag = A->stop_flag;

    while (1) {
        if (atomic_load_explicit(A->stop_flag, memory_order_relaxed)) break;
        int b0 = atomic_fetch_add_explicit(A->next_b0, 1, memory_order_relaxed);
        if (b0 >= A->C->num_blocks) break;

        S->min_lb = b0;
        S->max_dc = 0;
        S->max_de = 0;
        for (int lb = b0; lb < A->C->num_blocks; ++lb) {
            int dc = A->C->vdeg_core[lb * A->C->Z];
            int de = A->C->vdeg_ext[lb * A->C->Z];
            if (dc > S->max_dc) S->max_dc = dc;
            if (de > S->max_de) S->max_de = de;
        }
        uint64_t before = S->nodes;
        int v0 = b0 * A->C->Z;
        S->used[v0] = 1;
        S->sol[0] = v0;
        S->sol_len = 1;
        toggle_v(S, v0);
        int hit = dfs_bitset(S);
        toggle_v(S, v0);
        S->sol_len = 0;
        S->used[v0] = 0;
        A->nodes_per_b0[b0] = S->nodes - before;
        if (hit) {
            A->found = 1;
            A->found_len = S->found_len;
            A->found_total_wt = S->found_total_wt;
            memcpy(A->found_sol, S->found_sol, (size_t)S->found_len * sizeof(int));
            atomic_store_explicit(A->stop_flag, 1, memory_order_relaxed);
            break;
        }
        if (!atomic_load_explicit(A->stop_flag, memory_order_relaxed)) {
            atomic_fetch_add_explicit(A->completed_b0, 1, memory_order_relaxed);
        }
    }
    free(S);
    return NULL;
}

typedef struct {
    int found;
    int found_len;
    int found_total_wt;
    int found_sol[MAX_SOL];
    int expected_branches;
    int completed_branches;
    uint64_t total_nodes;
    uint64_t nodes_per_b0[MAX_BLOCKS];
    double elapsed_sec;
} SearchOut;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static int run_search(const BitsetCode *C, int W, int d_core_lb, int nthreads, SearchOut *out) {
    memset(out, 0, sizeof(*out));
    out->expected_branches = C->num_blocks;
    if (W < 1 || W >= MAX_SOL) return -1;

    double t0 = now_sec();
    atomic_int next_b0 = 0;
    atomic_int completed_b0 = 0;
    atomic_int stop_flag = 0;

    pthread_t th[4];
    ThreadArg args[4];
    for (int t = 0; t < nthreads; ++t) {
        memset(&args[t], 0, sizeof(args[t]));
        args[t].C = C;
        args[t].W = W;
        args[t].d_core_lb = d_core_lb;
        args[t].next_b0 = &next_b0;
        args[t].completed_b0 = &completed_b0;
        args[t].stop_flag = &stop_flag;
        args[t].nodes_per_b0 = out->nodes_per_b0;
        int rc = pthread_create(&th[t], NULL, thread_fn, &args[t]);
        if (rc != 0) {
            fprintf(stderr, "FATAL: pthread_create failed (rc=%d)\n", rc);
            atomic_store_explicit(&stop_flag, 1, memory_order_relaxed);
            for (int k = 0; k < t; ++k) pthread_join(th[k], NULL);
            return -2;
        }
    }
    for (int t = 0; t < nthreads; ++t) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "FATAL: pthread_join failed (rc=%d)\n", rc);
            return -3;
        }
    }
    out->elapsed_sec = now_sec() - t0;
    out->completed_branches = atomic_load_explicit(&completed_b0, memory_order_relaxed);

    for (int t = 0; t < nthreads; ++t) {
        if (args[t].found) {
            out->found = 1;
            out->found_len = args[t].found_len;
            out->found_total_wt = args[t].found_total_wt;
            memcpy(out->found_sol, args[t].found_sol, (size_t)out->found_len * sizeof(int));
            break;
        }
    }
    for (int i = 0; i < C->num_blocks; ++i) out->total_nodes += out->nodes_per_b0[i];
    if (!out->found && out->completed_branches != out->expected_branches) {
        fprintf(stderr, "FATAL: incomplete UNSAT search (%d/%d branches)\n",
                out->completed_branches, out->expected_branches);
        return -4;
    }
    return 0;
}

static int run_selftest(const char *data_dir) {
    printf("[PROVER B2 SELFTEST] Running 8 independent self-tests (compiler=%s)...\n", compiler_id());
    struct {
        int bg, ls, Z, layers, nsub;
        int subcols[8];
        int W, expect_found, expect_wt;
        const char *label;
    } cases[8] = {
        {1, 1, 3, 4, 0, {0}, 1, 0, 0, "BG1 E[4] Z=3 W=1 -> UNSAT"},
        {1, 1, 3, 4, 0, {0}, 2, 1, 2, "BG1 E[4] Z=3 W=2 -> SAT wt=2"},
        {1, 1, 48, 4, 0, {0}, 5, 0, 0, "BG1 E[4] Z=48 W=5 -> UNSAT"},
        {1, 1, 48, 4, 7, {4,7,8,14,17,24,25}, 7, 0, 0, "BG1 S7 Z=48 W=7 -> UNSAT"},
        {1, 1, 24, 4, 7, {4,7,8,14,17,24,25}, 8, 1, 8, "BG1 S7 Z=24 W=8 -> SAT wt=8"},
        {2, 1, 384, 4, 0, {0}, 7, 0, 0, "BG2 E[4] Z=384 W=7 -> UNSAT"},
        {2, 0, 2, 8, 5, {0,8,11,12,13}, 9, 0, 0, "BG2 E[8] Z=2 S5 W=9 -> UNSAT"},
        {2, 0, 2, 8, 5, {0,8,11,12,13}, 10, 1, 10, "BG2 E[8] Z=2 S5 W=10 -> SAT wt=10 (superset completeness)"},
    };
    BitsetCode *C = (BitsetCode *)calloc(1, sizeof(BitsetCode));
    if (!C) return 1;
    for (int i = 0; i < 8; ++i) {
        char csv_path[512];
        snprintf(csv_path, sizeof(csv_path), "%s/bg%d_ts38212_v1730.csv", data_dir, cases[i].bg);
        int rc = load_code(C, csv_path, cases[i].bg, cases[i].ls, cases[i].Z,
                           cases[i].layers, cases[i].subcols, cases[i].nsub);
        if (rc != 0) { fprintf(stderr, "FAIL load on %s rc=%d\n", cases[i].label, rc); free(C); return 1; }
        SearchOut out;
        rc = run_search(C, cases[i].W, 0, 2, &out);
        if (rc != 0) { fprintf(stderr, "FAIL search on %s rc=%d\n", cases[i].label, rc); free(C); return 1; }
        if (out.found != cases[i].expect_found) {
            fprintf(stderr, "FAIL %s: got found=%d expected=%d\n", cases[i].label, out.found, cases[i].expect_found);
            free(C);
            return 1;
        }
        if (out.found && out.found_total_wt != cases[i].expect_wt) {
            fprintf(stderr, "FAIL %s: got wt=%d expected=%d\n", cases[i].label, out.found_total_wt, cases[i].expect_wt);
            free(C);
            return 1;
        }
        printf("  PASS: %s (nodes=%llu)\n", cases[i].label, (unsigned long long)out.total_nodes);
    }
    free(C);
    printf("[PROVER B2 SELFTEST] ALL 8/8 SELF-TESTS PASSED!\n");
    return 0;
}

static int parse_strict_int(const char *s, int *out) {
    if (!s || *s == '\0') return 0;
    char *end = NULL;
    errno = 0;
    long v = strtol(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0' || v < -2147483647L || v > 2147483647L) return 0;
    *out = (int)v;
    return 1;
}

int main(int argc, char **argv) {
    const char *data_dir = "data";
    int bg = 1, ls = 1, Z = 384, layers = 4, W = 10, nthreads = 4, d_core_lb = 0;
    int subcols[MAX_BLOCKS], nsub = 0;
    int do_selftest = 0;
    const char *json_out = NULL;

    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--selftest")) do_selftest = 1;
        else if (!strcmp(argv[i], "--data") && i + 1 < argc) data_dir = argv[++i];
        else if (!strcmp(argv[i], "--bg") && i + 1 < argc && parse_strict_int(argv[i + 1], &bg)) ++i;
        else if (!strcmp(argv[i], "--ls") && i + 1 < argc && parse_strict_int(argv[i + 1], &ls)) ++i;
        else if (!strcmp(argv[i], "--Z") && i + 1 < argc && parse_strict_int(argv[i + 1], &Z)) ++i;
        else if (!strcmp(argv[i], "--layers") && i + 1 < argc && parse_strict_int(argv[i + 1], &layers)) ++i;
        else if (!strcmp(argv[i], "--W") && i + 1 < argc && parse_strict_int(argv[i + 1], &W)) ++i;
        else if (!strcmp(argv[i], "--d-core") && i + 1 < argc && parse_strict_int(argv[i + 1], &d_core_lb)) ++i;
        else if (!strcmp(argv[i], "--threads") && i + 1 < argc && parse_strict_int(argv[i + 1], &nthreads)) ++i;
        else if (!strcmp(argv[i], "--subcols") && i + 1 < argc) {
            const char *arg = argv[++i];
            if (*arg == '\0') { fprintf(stderr, "ERROR: empty --subcols\n"); return 2; }
            const char *p = arg;
            while (1) {
                const char *comma = strchr(p, ',');
                char tok[32];
                size_t len = comma ? (size_t)(comma - p) : strlen(p);
                if (len == 0 || len >= sizeof(tok)) { fprintf(stderr, "ERROR: invalid --subcols token\n"); return 2; }
                memcpy(tok, p, len);
                tok[len] = '\0';
                int v = 0;
                if (!parse_strict_int(tok, &v)) { fprintf(stderr, "ERROR: non-integer --subcols token: %s\n", tok); return 2; }
                if (nsub >= MAX_BLOCKS) { fprintf(stderr, "ERROR: too many subcols\n"); return 2; }
                subcols[nsub++] = v;
                if (!comma) break;
                p = comma + 1;
            }
        }
        else if (!strcmp(argv[i], "--json-out") && i + 1 < argc) {
            json_out = argv[++i];
            if (!json_out[0]) { fprintf(stderr, "ERROR: empty --json-out path\n"); return 2; }
        }
        else {
            fprintf(stderr, "ERROR: unknown, unsupported, or malformed argument: %s\n", argv[i]);
            return 2;
        }
    }
    if (!do_selftest) {
        if (bg != 1 && bg != 2) { fprintf(stderr, "ERROR: --bg must be 1 or 2\n"); return 2; }
        if (ls < 0 || ls > 7) { fprintf(stderr, "ERROR: --ls must be in 0..7\n"); return 2; }
        if (Z < 1 || Z > MAX_Z) { fprintf(stderr, "ERROR: --Z must be in 1..%d\n", MAX_Z); return 2; }
        if (layers < 4 || layers > 8) { fprintf(stderr, "ERROR: --layers must be in 4..8\n"); return 2; }
        if (W < 1 || W >= MAX_SOL) { fprintf(stderr, "ERROR: --W must be in 1..%d\n", MAX_SOL - 1); return 2; }
        if (d_core_lb < 0) { fprintf(stderr, "ERROR: --d-core must be >= 0\n"); return 2; }
        if (nthreads < 1 || nthreads > 4) { fprintf(stderr, "ERROR: --threads must be in 1..4\n"); return 2; }
    }

    if (do_selftest) return run_selftest(data_dir);

    char csv_path[512];
    snprintf(csv_path, sizeof(csv_path), "%s/bg%d_ts38212_v1730.csv", data_dir, bg);
    BitsetCode *C = (BitsetCode *)calloc(1, sizeof(BitsetCode));
    if (!C) return 2;
    int rc = load_code(C, csv_path, bg, ls, Z, layers, subcols, nsub);
    if (rc != 0) { fprintf(stderr, "ERROR load_code rc=%d\n", rc); free(C); return 2; }

    SearchOut out;
    rc = run_search(C, W, d_core_lb, nthreads, &out);
    if (rc != 0) { free(C); return 4; }

    printf("[C11-Bitset] BG%d E[%d] ls=%d Z=%d W=%d -> %s nodes=%llu branches=%d/%d t=%.3fs\n",
           bg, layers, ls, Z, W, out.found ? "FOUND" : "UNSAT",
           (unsigned long long)out.total_nodes, out.completed_branches, out.expected_branches,
           out.elapsed_sec);

    if (json_out) {
        FILE *jf = fopen(json_out, "w");
        if (!jf) { fprintf(stderr, "ERROR: cannot write %s\n", json_out); free(C); return 2; }
        int werr = 0;
        if (fprintf(jf, "{\n  \"receipt_type\": \"prover_b2_search\",\n  \"prover\": \"Prover_B2_C11_Bitset\",\n") < 0) werr = 1;
        if (fprintf(jf, "  \"compiler\": \"%s\",\n", compiler_id()) < 0) werr = 1;
        if (fprintf(jf, "  \"bg\": %d, \"ls\": %d, \"Z\": %d, \"layers\": %d, \"mode\": \"unpunc\",\n",
                    bg, ls, Z, layers) < 0) werr = 1;
        if (fprintf(jf, "  \"subcols\": [") < 0) werr = 1;
        for (int i = 0; i < nsub; ++i) {
            if (fprintf(jf, "%d%s", subcols[i], (i + 1 < nsub ? "," : "")) < 0) werr = 1;
        }
        if (fprintf(jf, "],\n") < 0) werr = 1;
        if (fprintf(jf, "  \"d_core_assumption\": %d, \"W\": %d,\n", d_core_lb, W) < 0) werr = 1;
        if (fprintf(jf, "  \"expected_branches\": %d, \"completed_branches\": %d,\n",
                    out.expected_branches, out.completed_branches) < 0) werr = 1;
        if (fprintf(jf, "  \"found\": %s, \"lower_bound_proved\": %s,\n",
                    out.found ? "true" : "false", out.found ? "false" : "true") < 0) werr = 1;
        if (out.found) {
            if (fprintf(jf, "  \"proved_lb\": null, \"witness_weight\": %d,\n", out.found_total_wt) < 0) werr = 1;
        } else {
            if (fprintf(jf, "  \"proved_lb\": %d, \"witness_weight\": null,\n", W + 1) < 0) werr = 1;
        }
        if (fprintf(jf, "  \"total_nodes\": %llu, \"elapsed_sec\": %.4f,\n",
                    (unsigned long long)out.total_nodes, out.elapsed_sec) < 0) werr = 1;
        if (fprintf(jf, "  \"nodes_per_b0\": [") < 0) werr = 1;
        for (int i = 0; i < C->num_blocks; ++i) {
            if (fprintf(jf, "%llu%s", (unsigned long long)out.nodes_per_b0[i], (i + 1 < C->num_blocks ? "," : "")) < 0) werr = 1;
        }
        if (fprintf(jf, "],\n") < 0) werr = 1;
        if (fprintf(jf, "  \"witness_core\": [") < 0) werr = 1;
        for (int i = 0; i < out.found_len; ++i) {
            int v = out.found_sol[i];
            if (fprintf(jf, "[%d,%d]%s", C->block_ids[v / Z], v % Z, (i + 1 < out.found_len ? "," : "")) < 0) werr = 1;
        }
        if (fprintf(jf, "]\n}\n") < 0) werr = 1;
        if (fflush(jf) != 0 || ferror(jf) != 0) werr = 1;
        if (fclose(jf) != 0) werr = 1;
        if (werr) {
            fprintf(stderr, "ERROR: failed writing or closing --json-out: %s\n", json_out);
            free(C);
            return 2;
        }
    }
    free(C);
    return 0;
}
