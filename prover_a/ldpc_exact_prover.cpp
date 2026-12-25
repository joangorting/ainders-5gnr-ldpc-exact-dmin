#include <cerrno>
// Exact Minimum Distance Prover (Prover A) for 3GPP TS 38.212 5G NR QC-LDPC Codes
// Zero external dependencies (C++17 standard library only).
// Author: Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark (ORCID: 0009-0001-5943-3957)
// License: MIT

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

static constexpr int MAX_SUPPORTED_W = 32;

struct BaseGraph {
    int bg_id = 1;
    int num_rows = 46;
    int num_cols = 68;
    int k_cols = 22;
    int core_cols = 26;
    int shift[46][68];

    void load(const string& csv_path, int bg, int ls, int Z) {
        bg_id = bg;
        num_rows = (bg == 1 ? 46 : 42);
        num_cols = (bg == 1 ? 68 : 52);
        k_cols = (bg == 1 ? 22 : 10);
        core_cols = k_cols + 4;
        for (int r = 0; r < 46; ++r)
            for (int c = 0; c < 68; ++c) shift[r][c] = -1;

        ifstream fin(csv_path);
        if (!fin) {
            cerr << "ERROR: cannot open " << csv_path << endl;
            exit(2);
        }
        string line;
        getline(fin, line);
        int count = 0;
        while (getline(fin, line)) {
            if (line.empty()) continue;
            vector<string> p;
            stringstream ss(line);
            string tok;
            while (getline(ss, tok, ',')) p.push_back(tok);
            if (p.size() < 10) continue;
            int r = stoi(p[0]);
            int c = stoi(p[1]);
            int v = stoi(p[2 + ls]);
            if (r >= 0 && r < num_rows && c >= 0 && c < num_cols) {
                shift[r][c] = v % Z;
                ++count;
            }
        }
        int expected = (bg == 1 ? 316 : 197);
        if (count != expected) {
            cerr << "ERROR: expected " << expected << " entries, got " << count << endl;
            exit(2);
        }
    }
};

struct QCInstance {
    int Z = 0;
    int num_blocks = 0;
    vector<int> block_ids;
    int M_core = 0;
    int M_ext = 0;
    int N_vars = 0;

    // Flat fixed-size arrays for zero-allocation hot DFS
    vector<array<int, 8>> v2c_core;
    vector<int> vdeg_core;
    vector<array<int, 8>> v2c_ext;
    vector<int> vdeg_ext;
    vector<int> v_block; // precomputed v / Z (eliminates integer division in hot loop)

    vector<vector<int>> c2v_core;
    vector<vector<int>> c2v_start; // c2v_start[cid][min_lb] = first index in c2v_core[cid] with v_block >= min_lb
    unordered_map<uint64_t, vector<int>> exact1;

    static uint64_t hash_chks_sorted(const int* sorted_a, int len) {
        uint64_t h = 14695981039346656037ULL ^ (uint64_t)len;
        for (int i = 0; i < len; ++i) {
            h ^= (uint64_t)(sorted_a[i] + 1);
            h *= 1099511628211ULL;
        }
        return h;
    }

    void finalize_tables() {
        c2v_start.assign(M_core, vector<int>(num_blocks + 1, 0));
        for (int cid = 0; cid < M_core; ++cid) {
            // c2v_core[cid] is already ordered by increasing lb because we push in lb = 0..num_blocks-1 order
            int sz = (int)c2v_core[cid].size();
            int ptr = 0;
            for (int lb = 0; lb <= num_blocks; ++lb) {
                while (ptr < sz && v_block[c2v_core[cid][ptr]] < lb) ++ptr;
                c2v_start[cid][lb] = ptr;
            }
        }
    }

    void build_unpunc(const BaseGraph& bg, int Z_, int layers, const vector<int>& subcols) {
        Z = Z_;
        block_ids.clear();
        if (subcols.empty()) {
            for (int b = 0; b < bg.core_cols; ++b) block_ids.push_back(b);
        } else {
            vector<uint8_t> seen(bg.core_cols, 0);
            for (int b : subcols) {
                if (b < 0 || b >= bg.core_cols) {
                    cerr << "ERROR: subcol out of range: " << b << " (expected 0.." << (bg.core_cols - 1) << ")" << endl;
                    exit(2);
                }
                if (seen[b]) {
                    cerr << "ERROR: duplicate subcol: " << b << endl;
                    exit(2);
                }
                seen[b] = 1;
            }
            block_ids = subcols;
        }
        num_blocks = (int)block_ids.size();
        M_core = 4 * Z;
        M_ext = max(0, layers - 4) * Z;
        if (layers - 4 > 8) { cerr << "ERROR: max 8 ext layers supported in fixed array" << endl; exit(2); }
        N_vars = num_blocks * Z;

        v2c_core.assign(N_vars, {});
        vdeg_core.assign(N_vars, 0);
        v2c_ext.assign(N_vars, {});
        vdeg_ext.assign(N_vars, 0);
        v_block.assign(N_vars, 0);
        c2v_core.assign(M_core, {});
        exact1.clear();

        for (int lb = 0; lb < num_blocks; ++lb) {
            int b = block_ids[lb];
            for (int pos = 0; pos < Z; ++pos) {
                int vid = lb * Z + pos;
                v_block[vid] = lb;
                int dc = 0, de = 0;
                for (int r = 0; r < 4; ++r) {
                    if (bg.shift[r][b] >= 0) {
                        int cid = r * Z + (pos - bg.shift[r][b] + Z) % Z;
                        v2c_core[vid][dc++] = cid;
                        c2v_core[cid].push_back(vid);
                    }
                }
                for (int r = 4; r < layers; ++r) {
                    if (bg.shift[r][b] >= 0) {
                        int eid = (r - 4) * Z + (pos - bg.shift[r][b] + Z) % Z;
                        v2c_ext[vid][de++] = eid;
                    }
                }
                sort(v2c_core[vid].begin(), v2c_core[vid].begin() + dc);
                vdeg_core[vid] = dc;
                vdeg_ext[vid] = de;
                if (dc >= 1 && dc <= 8) {
                    exact1[hash_chks_sorted(v2c_core[vid].data(), dc)].push_back(vid);
                }
            }
        }
        finalize_tables();
    }

    void build_punc_e4(const BaseGraph& bg, int Z_) {
        Z = Z_;
        block_ids.clear();
        for (int b = 2; b < bg.core_cols; ++b) block_ids.push_back(b);
        num_blocks = (int)block_ids.size();
        M_core = 2 * Z;
        M_ext = 0;
        N_vars = num_blocks * Z;

        v2c_core.assign(N_vars, {});
        vdeg_core.assign(N_vars, 0);
        v2c_ext.assign(N_vars, {});
        vdeg_ext.assign(N_vars, 0);
        v_block.assign(N_vars, 0);
        c2v_core.assign(M_core, {});
        exact1.clear();

        auto xor_shift = [&](vector<uint8_t>& poly, int s) {
            poly[(s % Z + Z) % Z] ^= 1;
        };

        for (int lb = 0; lb < num_blocks; ++lb) {
            int j = block_ids[lb];
            vector<uint8_t> c0(Z, 0), c1(Z, 0);
            int rem_rows[2];
            if (bg.bg_id == 1) {
                int s10 = bg.shift[1][0];
                int s00 = bg.shift[0][0], s01 = bg.shift[0][1];
                if (bg.shift[1][j] >= 0) xor_shift(c0, bg.shift[1][j] - s10);
                for (int e = 0; e < Z; ++e) if (c0[e]) xor_shift(c1, e + s00 - s01);
                if (bg.shift[0][j] >= 0) xor_shift(c1, bg.shift[0][j] - s01);
                rem_rows[0] = 2; rem_rows[1] = 3;
            } else {
                int s10 = bg.shift[1][0];
                int s31 = bg.shift[3][1];
                if (bg.shift[1][j] >= 0) xor_shift(c0, bg.shift[1][j] - s10);
                if (bg.shift[3][j] >= 0) xor_shift(c1, bg.shift[3][j] - s31);
                rem_rows[0] = 0; rem_rows[1] = 2;
            }
            vector<int> shifts_out[2];
            for (int r_out = 0; r_out < 2; ++r_out) {
                int rb = rem_rows[r_out];
                vector<uint8_t> acc(Z, 0);
                if (bg.shift[rb][0] >= 0) {
                    for (int e = 0; e < Z; ++e) if (c0[e]) xor_shift(acc, e + bg.shift[rb][0]);
                }
                if (bg.shift[rb][1] >= 0) {
                    for (int e = 0; e < Z; ++e) if (c1[e]) xor_shift(acc, e + bg.shift[rb][1]);
                }
                if (bg.shift[rb][j] >= 0) xor_shift(acc, bg.shift[rb][j]);
                for (int e = 0; e < Z; ++e) if (acc[e]) shifts_out[r_out].push_back(e);
            }
            for (int pos = 0; pos < Z; ++pos) {
                int vid = lb * Z + pos;
                v_block[vid] = lb;
                int dc = 0;
                for (int r_out = 0; r_out < 2; ++r_out) {
                    for (int s : shifts_out[r_out]) {
                        int cid = r_out * Z + (pos - s + Z) % Z;
                        if (dc >= 8) { cerr << "ERROR: punc col deg > 8" << endl; exit(2); }
                        v2c_core[vid][dc++] = cid;
                        c2v_core[cid].push_back(vid);
                    }
                }
                sort(v2c_core[vid].begin(), v2c_core[vid].begin() + dc);
                vdeg_core[vid] = dc;
                if (dc >= 1 && dc <= 8) {
                    exact1[hash_chks_sorted(v2c_core[vid].data(), dc)].push_back(vid);
                }
            }
        }
        finalize_tables();
    }

    vector<pair<int,int>> lift_punc_to_full(const BaseGraph& bg, const vector<int>& punc_vids) const {
        vector<uint8_t> c0(Z, 0), c1(Z, 0);
        vector<pair<int,int>> full;
        for (int v : punc_vids) {
            int j = block_ids[v / Z];
            int pos = v % Z;
            full.push_back({j, pos});
            if (bg.shift[1][j] >= 0) {
                int p0 = (pos - bg.shift[1][j] + bg.shift[1][0] + 2 * Z) % Z;
                c0[p0] ^= 1;
            }
        }
        if (bg.bg_id == 1) {
            for (int p0 = 0; p0 < Z; ++p0) if (c0[p0]) {
                int p1 = (p0 - bg.shift[0][0] + bg.shift[0][1] + 2 * Z) % Z;
                c1[p1] ^= 1;
            }
            for (int v : punc_vids) {
                int j = block_ids[v / Z], pos = v % Z;
                if (bg.shift[0][j] >= 0) {
                    int p1 = (pos - bg.shift[0][j] + bg.shift[0][1] + 2 * Z) % Z;
                    c1[p1] ^= 1;
                }
            }
        } else {
            for (int v : punc_vids) {
                int j = block_ids[v / Z], pos = v % Z;
                if (bg.shift[3][j] >= 0) {
                    int p1 = (pos - bg.shift[3][j] + bg.shift[3][1] + 2 * Z) % Z;
                    c1[p1] ^= 1;
                }
            }
        }
        for (int p = 0; p < Z; ++p) if (c0[p]) full.push_back({0, p});
        for (int p = 0; p < Z; ++p) if (c1[p]) full.push_back({1, p});
        sort(full.begin(), full.end());
        return full;
    }
};

struct WitnessAudit {
    bool syn_core_ok = false;
    int wt_core = 0, punc_core = 0;
    int wt_e5 = 0, punc_e5 = 0;
    int wt_e6 = 0, punc_e6 = 0;
    int wt_e7 = 0, punc_e7 = 0;
    int wt_e8 = 0, punc_e8 = 0;
    int wt_at_layers = 0, punc_at_layers = 0;
    int wt_full = 0, punc_full = 0;
};

WitnessAudit audit_witness(const BaseGraph& bg, int Z, const vector<pair<int,int>>& core_bits, int layers = 4) {
    WitnessAudit A;
    A.wt_core = (int)core_bits.size();
    for (auto [b, p] : core_bits) if (b >= 2) ++A.punc_core;

    A.syn_core_ok = !core_bits.empty();
    for (int r = 0; r < 4; ++r) {
        vector<uint8_t> syn(Z, 0);
        for (auto [b, p] : core_bits) {
            if (bg.shift[r][b] >= 0) syn[(p - bg.shift[r][b] + Z) % Z] ^= 1;
        }
        for (int t = 0; t < Z; ++t) if (syn[t]) A.syn_core_ok = false;
    }

    int ext_w[46] = {};
    for (int r = 4; r < bg.num_rows; ++r) {
        vector<uint8_t> syn(Z, 0);
        for (auto [b, p] : core_bits) {
            if (bg.shift[r][b] >= 0) syn[(p - bg.shift[r][b] + Z) % Z] ^= 1;
        }
        int w = 0;
        for (int t = 0; t < Z; ++t) w += syn[t];
        ext_w[r] = w;
    }
    A.wt_e5 = A.wt_core + ext_w[4];
    A.punc_e5 = A.punc_core + ext_w[4];
    A.wt_e6 = A.wt_e5 + ext_w[5];
    A.punc_e6 = A.punc_e5 + ext_w[5];
    A.wt_e7 = A.wt_e6 + ext_w[6];
    A.punc_e7 = A.punc_e6 + ext_w[6];
    A.wt_e8 = A.wt_e7 + ext_w[7];
    A.punc_e8 = A.punc_e7 + ext_w[7];
    int lim = min(layers, bg.num_rows);
    int tot_layers = 0;
    for (int r = 4; r < lim; ++r) tot_layers += ext_w[r];
    A.wt_at_layers = A.wt_core + tot_layers;
    A.punc_at_layers = A.punc_core + tot_layers;
    int tot = 0;
    for (int r = 4; r < bg.num_rows; ++r) tot += ext_w[r];
    A.wt_full = A.wt_core + tot;
    A.punc_full = A.punc_core + tot;
    return A;
}

struct ExactWorker {
    const QCInstance& I;
    int target_W = 0;
    int min_lb = 0;
    int max_deg_core = 0;
    int max_deg_ext = 0;
    bool use_exact1 = false;

    vector<uint8_t> in_unsat;
    vector<int> unsat_pos;
    int unsat_list[256];
    int n_unsat = 0;

    vector<uint8_t> in_ext;
    int n_ext = 0;

    vector<uint8_t> chosen;
    int sol[64];
    int sol_len = 0;

    int d_core_lb = 0;
    uint64_t nodes = 0;
    atomic<bool>& stop_flag;
    bool found = false;
    vector<int> found_cw;

    ExactWorker(const QCInstance& inst, atomic<bool>& sf, int d_core = 0)
        : I(inst), in_unsat(inst.M_core, 0), unsat_pos(inst.M_core, 0),
          in_ext(max(1, inst.M_ext), 0), chosen(inst.N_vars, 0), d_core_lb(d_core), stop_flag(sf) {}

    inline void toggle_core_chk(int cid) {
        if (in_unsat[cid]) {
            in_unsat[cid] = 0;
            int idx = unsat_pos[cid];
            int last = unsat_list[--n_unsat];
            unsat_list[idx] = last;
            unsat_pos[last] = idx;
        } else {
            if (n_unsat >= 256) {
                std::fprintf(stderr, "FATAL: unsat_list capacity (256) exceeded\n");
                std::abort();
            }
            in_unsat[cid] = 1;
            unsat_pos[cid] = n_unsat;
            unsat_list[n_unsat++] = cid;
        }
    }

    inline void toggle_var(int v) {
        int dc = I.vdeg_core[v];
        const auto& vc = I.v2c_core[v];
        for (int k = 0; k < dc; ++k) toggle_core_chk(vc[k]);
        int de = I.vdeg_ext[v];
        if (de) {
            const auto& ve = I.v2c_ext[v];
            for (int k = 0; k < de; ++k) {
                int eid = ve[k];
                if (in_ext[eid]) { in_ext[eid] = 0; --n_ext; }
                else { in_ext[eid] = 1; ++n_ext; }
            }
        }
    }

    inline int min_possible_wt() const {
        if (n_unsat == 0) return sol_len + n_ext;
        if (max_deg_core == 0) return 1000000;
        int r_min = (n_unsat + max_deg_core - 1) / max_deg_core;
        if (I.M_ext == 0 || n_ext == 0) return sol_len + r_min;
        if (max_deg_ext == 0) return sol_len + r_min + n_ext;
        if (max_deg_ext == 1) return sol_len + max(r_min, n_ext);
        int r1 = r_min;
        int best = r1 + max(0, n_ext - r1 * max_deg_ext);
        int r2 = max(r_min, n_ext / max_deg_ext);
        best = min(best, r2 + max(0, n_ext - r2 * max_deg_ext));
        int r3 = max(r_min, (n_ext + max_deg_ext - 1) / max_deg_ext);
        best = min(best, r3 + max(0, n_ext - r3 * max_deg_ext));
        return sol_len + best;
    }

    bool dfs() {
        if ((++nodes & 65535) == 0 && stop_flag.load(memory_order_relaxed)) return false;
        if (n_unsat == 0) {
            if (sol_len + n_ext <= target_W) {
                found = true;
                found_cw.assign(sol, sol + sol_len);
                return true;
            }
            // Complete superset continuation unless verified sol_len + d_core_lb > target_W
            if (sol_len >= target_W) return false;
            if (d_core_lb > 0 && sol_len + d_core_lb > target_W) return false;
            int min_vid = min_lb * I.Z;
            vector<int> blocked_here;
            for (int u = min_vid; u < I.N_vars; ++u) {
                if (chosen[u]) continue;
                chosen[u] = 1;
                sol[sol_len++] = u;
                toggle_var(u);
                bool hit = dfs();
                toggle_var(u);
                --sol_len;
                if (hit) {
                    chosen[u] = 0;
                    for (int prev : blocked_here) chosen[prev] = 0;
                    return true;
                }
                blocked_here.push_back(u);
                if (stop_flag.load(memory_order_relaxed)) {
                    for (int prev : blocked_here) chosen[prev] = 0;
                    return false;
                }
            }
            for (int prev : blocked_here) chosen[prev] = 0;
            return false;
        }
        if (min_possible_wt() > target_W) return false;
        int rem_core = target_W - sol_len;
        if (rem_core <= 0) return false;

        if (rem_core == 1 && use_exact1) {
            if (n_unsat >= 1 && n_unsat <= max_deg_core && n_unsat <= 8) {
                int tmp[8];
                for (int i = 0; i < n_unsat; ++i) tmp[i] = unsat_list[i];
                sort(tmp, tmp + n_unsat);
                uint64_t h = QCInstance::hash_chks_sorted(tmp, n_unsat);
                auto it = I.exact1.find(h);
                if (it != I.exact1.end()) {
                    for (int v : it->second) {
                        if (I.v_block[v] >= min_lb && !chosen[v] && I.vdeg_core[v] == n_unsat) {
                            bool eq = true;
                            for (int k = 0; k < n_unsat; ++k) {
                                if (I.v2c_core[v][k] != tmp[k]) { eq = false; break; }
                            }
                            if (!eq) continue;
                            int new_ext = n_ext;
                            int de = I.vdeg_ext[v];
                            const auto& ve = I.v2c_ext[v];
                            for (int k = 0; k < de; ++k) new_ext += (in_ext[ve[k]] ? -1 : 1);
                            if (new_ext == 0) {
                                sol[sol_len++] = v;
                                found = true;
                                found_cw.assign(sol, sol + sol_len);
                                return true;
                            }
                        }
                    }
                }
            }
            return false;
        }

        int best_cid = unsat_list[0];
        int best_cnt = 1000000;
        for (int i = 0; i < n_unsat; ++i) {
            int cid = unsat_list[i];
            const auto& vec = I.c2v_core[cid];
            int st = I.c2v_start[cid][min_lb];
            int sz = (int)vec.size();
            int cnt = 0;
            for (int j = st; j < sz; ++j) cnt += !chosen[vec[j]];
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cid = cid;
                if (cnt == 1) break;
            }
        }

        int cands[128];
        int nc = 0;
        {
            const auto& vec = I.c2v_core[best_cid];
            int st = I.c2v_start[best_cid][min_lb];
            int sz = (int)vec.size();
            for (int j = st; j < sz; ++j) {
                int v = vec[j];
                if (!chosen[v]) {
                    if (nc >= 128) {
                        std::fprintf(stderr, "FATAL: cands capacity (128) exceeded\n");
                        std::abort();
                    }
                    cands[nc++] = v;
                }
            }
        }

        for (int i = 0; i < nc; ++i) {
            int v = cands[i];
            chosen[v] = 1;
            sol[sol_len++] = v;
            toggle_var(v);
            if (dfs()) return true;
            toggle_var(v);
            --sol_len;
            chosen[v] = 0;
            if (stop_flag.load(memory_order_relaxed)) return false;
        }
        return false;
    }

    bool run_b0(int b0, int W) {
        target_W = W;
        min_lb = b0;
        max_deg_core = 0;
        max_deg_ext = 0;
        for (int lb = b0; lb < I.num_blocks; ++lb) {
            max_deg_core = max(max_deg_core, I.vdeg_core[lb * I.Z]);
            max_deg_ext = max(max_deg_ext, I.vdeg_ext[lb * I.Z]);
        }
        use_exact1 = (max_deg_core <= 8 && !I.exact1.empty());
        n_unsat = 0;
        n_ext = 0;
        sol_len = 0;
        int v0 = b0 * I.Z;
        chosen[v0] = 1;
        sol[sol_len++] = v0;
        toggle_var(v0);
        bool ok = dfs();
        toggle_var(v0);
        chosen[v0] = 0;
        return ok;
    }
};

struct RunResult {
    bool found = false;
    int W = 0;
    int expected_branches = 0;
    int completed_branches = 0;
    uint64_t total_nodes = 0;
    double elapsed_sec = 0.0;
    vector<uint64_t> nodes_per_b0;
    vector<int> found_vids;
};

RunResult search_weight(const QCInstance& inst, int W, int nthreads, int d_core_lb = 0) {
    if (W < 1 || W > MAX_SUPPORTED_W) {
        cerr << "ERROR: unsupported search cutoff W=" << W << " (supported range 1.." << MAX_SUPPORTED_W << ")" << endl;
        exit(2);
    }
    auto t0 = chrono::steady_clock::now();
    atomic<int> next_b0(0);
    atomic<int> done_b0(0);
    atomic<bool> stop_flag(false);
    RunResult R;
    R.W = W;
    R.expected_branches = inst.num_blocks;
    R.nodes_per_b0.assign(inst.num_blocks, 0);

    vector<thread> pool;
    vector<uint8_t> thr_found(nthreads, 0);
    vector<vector<int>> thr_cw(nthreads);

    for (int t = 0; t < nthreads; ++t) {
        pool.emplace_back([&, t]() {
            ExactWorker worker(inst, stop_flag, d_core_lb);
            while (true) {
                if (stop_flag.load(memory_order_relaxed)) break;
                int b0 = next_b0.fetch_add(1, memory_order_relaxed);
                if (b0 >= inst.num_blocks) break;
                uint64_t before = worker.nodes;
                if (worker.run_b0(b0, W)) {
                    R.nodes_per_b0[b0] = worker.nodes - before;
                    thr_found[t] = 1;
                    thr_cw[t] = worker.found_cw;
                    stop_flag.store(true, memory_order_relaxed);
                    break;
                }
                R.nodes_per_b0[b0] = worker.nodes - before;
                if (!stop_flag.load(memory_order_relaxed)) {
                    done_b0.fetch_add(1, memory_order_relaxed);
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    for (int t = 0; t < nthreads; ++t) {
        if (thr_found[t]) { R.found = true; R.found_vids = thr_cw[t]; break; }
    }
    R.completed_branches = done_b0.load(memory_order_relaxed);
    for (uint64_t x : R.nodes_per_b0) R.total_nodes += x;
    R.elapsed_sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    return R;
}

static string compiler_id() {
#if defined(__clang__)
    ostringstream oss;
    oss << "clang-" << __clang_major__ << "." << __clang_minor__ << "." << __clang_patchlevel__;
#ifdef __apple_build_version__
    oss << " (apple-" << __apple_build_version__ << ")";
#endif
    return oss.str();
#elif defined(__GNUC__)
    ostringstream oss;
    oss << "gcc-" << __GNUC__ << "." << __GNUC_MINOR__ << "." << __GNUC_PATCHLEVEL__;
    return oss.str();
#else
    return "unknown";
#endif
}

int run_selftest(const string& data_dir) {
    cout << "[SELFTEST] Running exact ground-truth self-tests (compiler=" << compiler_id() << ")..." << endl;
    struct Case { int bg, ls, Z, layers; bool punc; vector<int> subcols; int expected_d; string label; };
    vector<Case> tests = {
        {1, 1, 3,  4, false, {}, 2, "BG1 E[4] Z=3"},
        {1, 1, 3,  4, true,  {}, 2, "BG1 punc E[4] Z=3"},
        {1, 1, 12, 4, false, {}, 4, "BG1 E[4] Z=12"},
        {1, 1, 24, 4, false, {}, 5, "BG1 E[4] Z=24"},
        {1, 1, 48, 4, false, {}, 6, "BG1 E[4] Z=48"},
        {1, 1, 48, 4, false, {4,7,8,14,17,24,25}, 8, "BG1 S7 Z=48"},
        {1, 1, 96, 4, false, {4,7,8,14,17,24,25}, 14, "BG1 S7 Z=96"},
        {2, 1, 3,  4, false, {}, 3, "BG2 E[4] Z=3"},
        {2, 1, 3,  4, true,  {}, 2, "BG2 punc E[4] Z=3"},
        {2, 1, 384,4, false, {}, 8, "BG2 E[4] Z=384"},
        {2, 0, 2,  8, false, {0,8,11,12,13}, 10, "BG2 E[8] ls=0 Z=2 S5 (superset completeness)"},
        {2, 0, 2, 10, false, {}, 4, "BG2 E[10] ls=0 Z=2 (layers > 8 witness weight)"},
    };
    for (const auto& tc : tests) {
        BaseGraph bg;
        bg.load(data_dir + (tc.bg == 1 ? "/bg1_ts38212_v1730.csv" : "/bg2_ts38212_v1730.csv"), tc.bg, tc.ls, tc.Z);
        QCInstance inst;
        if (tc.punc) inst.build_punc_e4(bg, tc.Z);
        else inst.build_unpunc(bg, tc.Z, tc.layers, tc.subcols);

        int found_d = -1;
        for (int w = 1; w <= tc.expected_d + 1; ++w) {
            auto r = search_weight(inst, w, 2);
            if (r.found) {
                vector<pair<int,int>> core_bits;
                if (tc.punc) core_bits = inst.lift_punc_to_full(bg, r.found_vids);
                else {
                    for (int v : r.found_vids) core_bits.push_back({inst.block_ids[v / tc.Z], v % tc.Z});
                }
                auto aud = audit_witness(bg, tc.Z, core_bits, tc.layers);
                if (!aud.syn_core_ok) {
                    cerr << "FAIL: invalid syndrome on " << tc.label << endl;
                    return 1;
                }
                int w_check = tc.punc ? aud.punc_core : aud.wt_at_layers;
                if (w_check != w) {
                    cerr << "FAIL: weight mismatch on " << tc.label << " got " << w_check << " expected " << w << endl;
                    return 1;
                }
                found_d = w;
                break;
            }
        }
        if (found_d != tc.expected_d) {
            cerr << "FAIL: " << tc.label << " got d=" << found_d << " expected " << tc.expected_d << endl;
            return 1;
        }
        cout << "  PASS: " << tc.label << " -> exact d=" << found_d << endl;
    }
    cout << "[SELFTEST] ALL 12/12 SELF-TESTS PASSED!" << endl;
    return 0;
}

static bool parse_strict_int(const char* s, int& out) {
    if (!s || *s == '\0') return false;
    char* end = nullptr;
    errno = 0;
    long v = strtol(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0' || v < -2147483647L || v > 2147483647L) return false;
    out = (int)v;
    return true;
}

int main(int argc, char** argv) {
    string data_dir = "data";
    string mode = "unpunc";
    int bg_id = 1, ls = 1, Z = 384, layers = 4;
    int w_min = 1, w_max = 12, nthreads = 4, d_core_lb = 0;
    vector<int> subcols;
    string json_out = "";

    auto need_int = [&](const string& flag, int& i, int& dst) {
        if (i + 1 >= argc || !parse_strict_int(argv[++i], dst)) {
            cerr << "ERROR: invalid integer for " << flag << endl;
            exit(2);
        }
    };

    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--selftest") { mode = "selftest"; }
        else if (a == "--data" && i + 1 < argc) data_dir = argv[++i];
        else if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--bg") need_int(a, i, bg_id);
        else if (a == "--ls") need_int(a, i, ls);
        else if (a == "--Z") need_int(a, i, Z);
        else if (a == "--layers") need_int(a, i, layers);
        else if (a == "--wmin") need_int(a, i, w_min);
        else if (a == "--wmax") need_int(a, i, w_max);
        else if (a == "--d-core") need_int(a, i, d_core_lb);
        else if (a == "--threads") need_int(a, i, nthreads);
        else if (a == "--subcols" && i + 1 < argc) {
            string raw_sc = argv[++i];
            if (raw_sc.empty() || raw_sc.front() == ',' || raw_sc.back() == ',') {
                cerr << "ERROR: empty or trailing comma in --subcols: '" << raw_sc << "'" << endl;
                return 2;
            }
            stringstream ss(raw_sc); string tok;
            while (getline(ss, tok, ',')) {
                int v = 0;
                if (tok.empty() || !parse_strict_int(tok.c_str(), v)) {
                    cerr << "ERROR: invalid integer in --subcols: '" << tok << "'" << endl;
                    return 2;
                }
                subcols.push_back(v);
            }
            if (subcols.empty()) { cerr << "ERROR: empty --subcols" << endl; return 2; }
        }
        else if (a == "--json-out" && i + 1 < argc) {
            json_out = argv[++i];
            if (json_out.empty()) { cerr << "ERROR: empty --json-out path" << endl; return 2; }
        }
        else { cerr << "ERROR: unknown or incomplete argument: " << a << endl; return 2; }
    }
    if (mode != "selftest") {
        if (bg_id != 1 && bg_id != 2) { cerr << "ERROR: --bg must be 1 or 2" << endl; return 2; }
        if (ls < 0 || ls > 7) { cerr << "ERROR: --ls must be in 0..7" << endl; return 2; }
        if (Z < 1 || Z > 384) { cerr << "ERROR: --Z must be in 1..384" << endl; return 2; }
        if (layers < 4 || layers > 12) { cerr << "ERROR: --layers must be in 4..12" << endl; return 2; }
        if (d_core_lb < 0) { cerr << "ERROR: --d-core must be >= 0" << endl; return 2; }
        if (nthreads < 1 || nthreads > 4) { cerr << "ERROR: --threads must be in 1..4" << endl; return 2; }
    }

    if (mode == "selftest") return run_selftest(data_dir);
    if (mode != "unpunc" && mode != "punc") {
        cerr << "ERROR: unsupported --mode " << mode << " (expected unpunc or punc)" << endl;
        return 2;
    }
    if (w_min < 1 || w_max < w_min || w_max > MAX_SUPPORTED_W) {
        cerr << "ERROR: invalid weight range [" << w_min << ", " << w_max << "] (supported 1.." << MAX_SUPPORTED_W << ")" << endl;
        return 2;
    }

    BaseGraph bg;
    bg.load(data_dir + (bg_id == 1 ? "/bg1_ts38212_v1730.csv" : "/bg2_ts38212_v1730.csv"), bg_id, ls, Z);
    QCInstance inst;
    if (mode == "punc") {
        if (layers != 4) { cerr << "ERROR: punc mode supports layers=4" << endl; return 2; }
        if (!subcols.empty()) { cerr << "ERROR: punc mode does not support --subcols" << endl; return 2; }
        inst.build_punc_e4(bg, Z);
    } else {
        inst.build_unpunc(bg, Z, layers, subcols);
    }

    bool lower_bound_proved = false;
    int proved_lb = 0;
    int witness_weight = -1;
    int exact_d = -1;
    vector<pair<int,int>> witness_core;
    WitnessAudit aud;
    vector<RunResult> history;

    for (int w = w_min; w <= w_max; ++w) {
        auto r = search_weight(inst, w, nthreads, d_core_lb);
        history.push_back(r);
        if (r.found) {
            if (mode == "punc") witness_core = inst.lift_punc_to_full(bg, r.found_vids);
            else {
                for (int v : r.found_vids) witness_core.push_back({inst.block_ids[v / Z], v % Z});
                sort(witness_core.begin(), witness_core.end());
            }
            aud = audit_witness(bg, Z, witness_core, layers);
            if (!aud.syn_core_ok) { cerr << "INTERNAL ERROR: witness failed syndrome check!" << endl; return 3; }
            witness_weight = (mode == "punc") ? aud.punc_core : aud.wt_at_layers;
            if (witness_weight > w || witness_weight <= 0) {
                cerr << "INTERNAL ERROR: witness weight " << witness_weight << " incompatible with cutoff " << w << endl;
                return 3;
            }
            if (witness_weight == 1 || (lower_bound_proved && proved_lb == witness_weight)) {
                exact_d = witness_weight;
            }
            cout << "BG" << bg_id << " mode=" << mode << " E[" << layers << "] ls=" << ls << " Z=" << Z
                 << " w=" << w << " FOUND wt=" << witness_weight << " exact_d=" << exact_d
                 << " syn_ok=" << aud.syn_core_ok
                 << " wt4=" << aud.wt_core << " punc4=" << aud.punc_core
                 << " wt5=" << aud.wt_e5 << " punc5=" << aud.punc_e5
                 << " wt6=" << aud.wt_e6 << " punc6=" << aud.punc_e6
                 << " wt7=" << aud.wt_e7 << " wt8=" << aud.wt_e8
                 << " wtFull=" << aud.wt_full
                 << " nodes=" << r.total_nodes << " t=" << fixed << setprecision(3) << r.elapsed_sec << "s" << endl;
            break;
        } else {
            if (r.completed_branches != r.expected_branches) {
                cerr << "INTERNAL ERROR: incomplete UNSAT search (" << r.completed_branches << "/" << r.expected_branches << ")" << endl;
                return 4;
            }
            lower_bound_proved = true;
            proved_lb = w + 1;
            cout << "BG" << bg_id << " mode=" << mode << " E[" << layers << "] ls=" << ls << " Z=" << Z
                 << " w=" << w << " UNSAT (d >= " << proved_lb << ")"
                 << " branches=" << r.completed_branches << "/" << r.expected_branches
                 << " nodes=" << r.total_nodes << " t=" << fixed << setprecision(3) << r.elapsed_sec << "s" << endl;
        }
    }

    if (!json_out.empty()) {
        ofstream jf(json_out);
        if (!jf.is_open()) {
            cerr << "ERROR: cannot open --json-out for writing: " << json_out << endl;
            return 2;
        }
        jf << "{\n";
        jf << "  \"receipt_type\": \"prover_a_search\",\n";
        jf << "  \"bg\": " << bg_id << ",\n";
        jf << "  \"mode\": \"" << mode << "\",\n";
        jf << "  \"layers\": " << layers << ",\n";
        jf << "  \"ls\": " << ls << ",\n";
        jf << "  \"Z\": " << Z << ",\n";
        jf << "  \"compiler\": \"" << compiler_id() << "\",\n";
        jf << "  \"subcols\": [";
        for (size_t i = 0; i < subcols.size(); ++i) jf << subcols[i] << (i + 1 < subcols.size() ? "," : "");
        jf << "],\n";
        jf << "  \"d_core_assumption\": " << d_core_lb << ",\n";
        jf << "  \"search_wmin\": " << w_min << ",\n";
        jf << "  \"search_wmax\": " << w_max << ",\n";
        jf << "  \"lower_bound_proved\": " << (lower_bound_proved ? "true" : "false") << ",\n";
        if (lower_bound_proved) jf << "  \"proved_lb\": " << proved_lb << ",\n";
        else jf << "  \"proved_lb\": null,\n";
        if (witness_weight > 0) jf << "  \"witness_weight\": " << witness_weight << ",\n";
        else jf << "  \"witness_weight\": null,\n";
        if (exact_d > 0) jf << "  \"exact_d\": " << exact_d << ",\n";
        else jf << "  \"exact_d\": null,\n";
        jf << "  \"witness_core\": [";
        for (size_t i = 0; i < witness_core.size(); ++i) {
            jf << "[" << witness_core[i].first << "," << witness_core[i].second << "]"
               << (i + 1 < witness_core.size() ? "," : "");
        }
        jf << "],\n";
        jf << "  \"witness_audit\": {"
           << "\"syn_core_ok\":" << (aud.syn_core_ok ? "true" : "false")
           << ",\"wt_core\":" << aud.wt_core << ",\"punc_core\":" << aud.punc_core
           << ",\"wt_e5\":" << aud.wt_e5 << ",\"punc_e5\":" << aud.punc_e5
           << ",\"wt_e6\":" << aud.wt_e6 << ",\"punc_e6\":" << aud.punc_e6
           << ",\"wt_e7\":" << aud.wt_e7 << ",\"punc_e7\":" << aud.punc_e7
           << ",\"wt_e8\":" << aud.wt_e8 << ",\"punc_e8\":" << aud.punc_e8
           << ",\"wt_full\":" << aud.wt_full << ",\"punc_full\":" << aud.punc_full << "},\n";
        jf << "  \"steps\": [\n";
        for (size_t i = 0; i < history.size(); ++i) {
            const auto& h = history[i];
            jf << "    {\"w\":" << h.W << ",\"found\":" << (h.found ? "true" : "false")
               << ",\"expected_branches\":" << h.expected_branches
               << ",\"completed_branches\":" << h.completed_branches
               << ",\"nodes\":" << h.total_nodes << ",\"elapsed_sec\":" << fixed << setprecision(4) << h.elapsed_sec
               << ",\"nodes_per_b0\":[";
            for (size_t j = 0; j < h.nodes_per_b0.size(); ++j)
                jf << h.nodes_per_b0[j] << (j + 1 < h.nodes_per_b0.size() ? "," : "");
            jf << "]}" << (i + 1 < history.size() ? "," : "") << "\n";
        }
        jf << "  ]\n}\n";
        jf.flush();
        bool write_ok = jf.good();
        jf.close();
        if (!write_ok || jf.fail()) {
            cerr << "ERROR: failed writing or closing --json-out: " << json_out << endl;
            return 2;
        }
    }
    return 0;
}
