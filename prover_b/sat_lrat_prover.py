#!/usr/bin/env python3
r"""
Independent Layer 2 SAT + LRAT Lower-Bound Prover (Prover B1)
for 3GPP TS 38.212 BG1 & BG2 Quasi-Cyclic LDPC Codes.

Encodes the exact symmetry-broken minimum-weight existence query:
    exists c in F_2^{n_blocks * Z},
        H_core * c = 0 (mod 2),
        wt_core(c) + wt_ext(H_ext * c) <= W,
        min active block = b0, c_{b0, 0} = 1, c_{j, p} = 0 for all j < b0,
as a DIMACS CNF instance via Tseitin 3-XOR decomposition and Sinz (2005)
sequential-counter cardinality constraints. Solved by CaDiCaL emitting
LRAT UNSAT proofs verified by `lrat-check` with strict whitespace-normalized
affirmative-line checking and SHA-256 digests of every CNF and LRAT proof.

Author: Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark
License: MIT
"""

import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


def resolve_executable(name_or_path: str, fallback_local: str = ""):
    if name_or_path:
        exp = os.path.expanduser(name_or_path)
        if os.path.isfile(exp) and os.access(exp, os.X_OK):
            return os.path.abspath(exp)
        found = shutil.which(name_or_path)
        if found:
            return os.path.abspath(found)
        return None
    if fallback_local:
        found = shutil.which(fallback_local)
        if found:
            return os.path.abspath(found)
        exp = os.path.expanduser(f"~/.local/bin/{fallback_local}")
        if os.path.isfile(exp) and os.access(exp, os.X_OK):
            return os.path.abspath(exp)
    return None


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


_LRAT_ALLOWED_LINE_PATTERNS = (
    re.compile(r"^c VERIFIED$"),
    re.compile(r"^s VERIFIED$"),
    re.compile(r"^c parsed a formula with \d+ variables and \d+ clauses$"),
    re.compile(r"^c allocated(?: \d+)+$"),
    re.compile(r"^c Added clauses = \d+\. Deleted clauses = \d+\. Max live clauses = \d+$"),
    re.compile(r"^c verification time = \d+(?:\.\d+)? secs$"),
)


def verify_lrat_checker_output(returncode, stdout, stderr):
    """Strict allowlist LRAT checker verdict grammar.

    Requires exit code 0, empty stderr, at least one affirmative verdict line
    (`c VERIFIED` or `s VERIFIED`), and every non-empty stdout line matching the
    known lrat-check output grammar. Any unrecognized or conflicting status line
    (e.g., `s SATISFIABLE`, `s UNKNOWN`, `s REJECTED`, `c NOT VERIFIED`) is rejected.
    """
    if returncode != 0:
        return False
    if (stderr or "").strip():
        return False
    lines = [" ".join(ln.strip().split()) for ln in (stdout or "").splitlines() if ln.strip()]
    if not lines:
        return False
    has_affirmative = False
    for line in lines:
        if not any(pat.match(line) for pat in _LRAT_ALLOWED_LINE_PATTERNS):
            return False
        if line in ("c VERIFIED", "s VERIFIED"):
            has_affirmative = True
    return has_affirmative

def parse_subcols(raw: str, core_cols: int):
    """Strictly parse unique, in-range block column identifiers."""
    if not raw:
        return []
    if raw.startswith(",") or raw.endswith(","):
        raise ValueError(f"Empty or trailing comma in --subcols: {raw!r}")
    out = []
    seen = set()
    for tok in raw.split(","):
        if not tok or not tok.isdigit():
            raise ValueError(f"Invalid non-negative integer in --subcols: {tok!r}")
        b = int(tok)
        if b < 0 or b >= core_cols:
            raise ValueError(f"Subcol {b} out of range 0..{core_cols - 1}")
        if b in seen:
            raise ValueError(f"Duplicate subcol in --subcols: {b}")
        seen.add(b)
        out.append(b)
    return out


def load_bg(csv_path: str, bg: int, ls: int, Z: int):
    k_cols = 22 if bg == 1 else 10
    core_cols = k_cols + 4
    num_rows = 46 if bg == 1 else 42
    shifts = {}
    with open(csv_path, newline="") as f:
        for row in csv.DictReader(f):
            r = int(row["row"])
            c = int(row["col"])
            sh = int(row[f"ls{ls}"]) % Z
            shifts[(r, c)] = sh
    return shifts, num_rows, k_cols, core_cols


def validate_b1_params(bg: int, ls: int, Z: int, layers: int, W: int):
    """Centralized strict parameter validation for both callable API and CLI."""
    if type(bg) is not int or bg not in (1, 2):
        raise ValueError(f"Invalid bg (must be strict int 1 or 2): {bg!r}")
    if type(ls) is not int or not (0 <= ls <= 7):
        raise ValueError(f"Invalid ls (must be strict int 0..7): {ls!r}")
    if type(Z) is not int or not (1 <= Z <= 384):
        raise ValueError(f"Invalid Z (must be strict int 1..384): {Z!r}")
    max_layers = 46 if bg == 1 else 42
    if type(layers) is not int or not (4 <= layers <= max_layers):
        raise ValueError(f"Invalid layers (must be strict int 4..{max_layers} for BG{bg}): {layers!r}")
    if type(W) is not int or W < 1:
        raise ValueError(f"Invalid W (must be positive strict int): {W!r}")


def validate_witness_core(shifts, Z: int, layers: int, core_cols: int, active_blocks, W: int, witness, expected_b0=None):
    """Independently verify any SAT witness returned by CaDiCaL against active branch suffix, anchor, and all core/ext rows."""
    if not witness:
        raise RuntimeError("SAT witness is empty")
    allowed = set(active_blocks)
    seen = set()
    for b, p in witness:
        if type(b) is not int or type(p) is not int or b not in allowed or not (0 <= p < Z) or (b, p) in seen:
            raise RuntimeError(f"Invalid, out-of-branch, or duplicate witness coordinate ({b!r},{p!r})")
        seen.add((b, p))
    if expected_b0 is not None and (expected_b0, 0) not in seen:
        raise RuntimeError(f"SAT witness missing mandatory branch anchor ({expected_b0}, 0)")
    for r in range(4):
        syn = set()
        for b, p in seen:
            sh = shifts.get((r, b))
            if sh is not None:
                t = (p - sh) % Z
                syn.symmetric_difference_update({t})
        if syn:
            raise RuntimeError(f"SAT witness failed core parity check row {r} ({len(syn)} unsat)")
    ext_wt = 0
    for r in range(4, layers):
        syn = set()
        for b, p in seen:
            sh = shifts.get((r, b))
            if sh is not None:
                t = (p - sh) % Z
                syn.symmetric_difference_update({t})
        ext_wt += len(syn)
    tot_wt = len(seen) + ext_wt
    if tot_wt <= 0 or tot_wt > W:
        raise RuntimeError(f"SAT witness total weight {tot_wt} outside 1..{W}")
    return tot_wt


def add_xor_zero_clauses(lits, clauses, next_var):
    """Encode XOR(lits) = 0 via Tseitin 3-XOR chains."""
    if not lits:
        return next_var
    if len(lits) == 1:
        clauses.append([-lits[0]])
        return next_var
    if len(lits) == 2:
        a, b = lits
        clauses.append([-a, b])
        clauses.append([a, -b])
        return next_var
    cur = lits[0]
    for i in range(1, len(lits) - 1):
        b = lits[i]
        y = next_var
        next_var += 1
        clauses.append([-cur, -b, -y])
        clauses.append([-cur, b, y])
        clauses.append([cur, -b, y])
        clauses.append([cur, b, -y])
        cur = y
    last = lits[-1]
    clauses.append([-cur, last])
    clauses.append([cur, -last])
    return next_var


def add_xor_eq_var(lits, target_var, clauses, next_var):
    """Encode XOR(lits) = target_var via XOR(lits + [target_var]) = 0."""
    return add_xor_zero_clauses(list(lits) + [target_var], clauses, next_var)


def add_at_most_k_sinz(x_vars, k, clauses, next_var):
    """Sinz (2005) sequential counter encoding sum(x_vars) <= k."""
    n = len(x_vars)
    if k >= n:
        return next_var
    if k <= 0:
        for x in x_vars:
            clauses.append([-x])
        return next_var
    s = [[0] * (k + 1) for _ in range(n)]
    for i in range(n - 1):
        for j in range(1, k + 1):
            s[i][j] = next_var
            next_var += 1
    clauses.append([-x_vars[0], s[0][1]])
    for j in range(2, k + 1):
        clauses.append([-s[0][j]])
    for i in range(1, n - 1):
        clauses.append([-x_vars[i], s[i][1]])
        clauses.append([-s[i - 1][1], s[i][1]])
        for j in range(2, k + 1):
            clauses.append([-x_vars[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-x_vars[i], -s[i - 1][k]])
    clauses.append([-x_vars[n - 1], -s[n - 2][k]])
    return next_var


def build_cnf_for_b0(shifts, Z: int, layers: int, block_ids, b0_idx: int, W: int):
    """Build exact DIMACS CNF for canonical symmetry-broken branch b0_idx."""
    active_blocks = block_ids[b0_idx:]
    b0 = active_blocks[0]
    next_var = 1
    var_id = {}
    for b in active_blocks:
        for p in range(Z):
            var_id[(b, p)] = next_var
            next_var += 1

    clauses = []
    clauses.append([var_id[(b0, 0)]])

    for r in range(4):
        for t in range(Z):
            lits = []
            for b in active_blocks:
                sh = shifts.get((r, b))
                if sh is not None:
                    lits.append(var_id[(b, (t + sh) % Z)])
            next_var = add_xor_zero_clauses(lits, clauses, next_var)

    ext_vars = []
    for r in range(4, layers):
        for t in range(Z):
            lits = []
            for b in active_blocks:
                sh = shifts.get((r, b))
                if sh is not None:
                    lits.append(var_id[(b, (t + sh) % Z)])
            if lits:
                ev = next_var
                next_var += 1
                ext_vars.append(ev)
                next_var = add_xor_eq_var(lits, ev, clauses, next_var)

    all_wt_vars = [var_id[(b, p)] for b in active_blocks for p in range(Z) if not (b == b0 and p == 0)] + ext_vars
    next_var = add_at_most_k_sinz(all_wt_vars, W - 1, clauses, next_var)
    return next_var - 1, clauses, var_id, ext_vars


def serialize_dimacs_bytes(nvars: int, clauses) -> bytes:
    parts = [f"p cnf {nvars} {len(clauses)}\n"]
    parts.extend(" ".join(str(x) for x in cl) + " 0\n" for cl in clauses)
    return "".join(parts).encode("ascii")


def write_dimacs(path: str, nvars: int, clauses) -> str:
    payload = serialize_dimacs_bytes(nvars, clauses)
    with open(path, "wb") as f:
        f.write(payload)
    return hashlib.sha256(payload).hexdigest()


def run_sat_lrat(data_dir: str, bg: int, ls: int, Z: int, layers: int, W: int,
                 subcols, cadical_bin: str, lrat_bin: str, keep_dir: str = ""):
    validate_b1_params(bg, ls, Z, layers, W)
    csv_path = os.path.join(data_dir, f"bg{bg}_ts38212_v1730.csv")
    shifts, num_rows, k_cols, core_cols = load_bg(csv_path, bg, ls, Z)
    if subcols is None:
        subcols_list = []
    else:
        subcols_list = list(subcols)
        if not isinstance(subcols, (list, tuple)) and len(subcols_list) == 0:
            raise ValueError("Empty subcols iterable is not permitted")
    if subcols_list:
        seen = set()
        for b in subcols_list:
            if type(b) is not int or b < 0 or b >= core_cols or b in seen:
                raise ValueError(f"Invalid or duplicate subcol (must be strict int): {b!r}")
            seen.add(b)
        block_ids = list(subcols_list)
    else:
        block_ids = list(range(core_cols))

    t0 = time.monotonic()
    b0_records = []
    found_witness = None
    found_weight = None

    ctx = tempfile.TemporaryDirectory() if not keep_dir else None
    workdir = keep_dir if keep_dir else ctx.name
    os.makedirs(workdir, exist_ok=True)

    try:
        for b0_idx, b0 in enumerate(block_ids):
            tb = time.monotonic()
            nvars, clauses, var_id, _ = build_cnf_for_b0(shifts, Z, layers, block_ids, b0_idx, W)
            cnf_path = os.path.join(workdir, f"bg{bg}_ls{ls}_Z{Z}_E{layers}_W{W}_b{b0}.cnf")
            lrat_path = os.path.join(workdir, f"bg{bg}_ls{ls}_Z{Z}_E{layers}_W{W}_b{b0}.lrat")
            cnf_sha = write_dimacs(cnf_path, nvars, clauses)

            res = subprocess.run(
                [cadical_bin, "--lrat", "--no-binary", cnf_path, lrat_path],
                capture_output=True, text=True
            )
            dt_sat = time.monotonic() - tb
            if res.returncode == 20:
                chk = subprocess.run([lrat_bin, cnf_path, lrat_path], capture_output=True, text=True)
                ok = verify_lrat_checker_output(chk.returncode, chk.stdout, chk.stderr)
                if not ok:
                    raise RuntimeError(
                        f"LRAT verification FAILED on b0={b0}: rc={chk.returncode} "
                        f"out={chk.stdout.strip()!r} err={chk.stderr.strip()!r}"
                    )
                lrat_bytes = os.path.getsize(lrat_path)
                lrat_sha = sha256_file(lrat_path)
                b0_records.append({
                    "b0": b0,
                    "status": "UNSAT_LRAT_VERIFIED",
                    "nvars": nvars,
                    "nclauses": len(clauses),
                    "cnf_sha256": cnf_sha,
                    "lrat_bytes": lrat_bytes,
                    "lrat_sha256": lrat_sha,
                    "elapsed_sec": round(dt_sat, 4),
                })
                if not keep_dir:
                    os.remove(cnf_path)
                    os.remove(lrat_path)
            elif res.returncode == 10:
                trues = set()
                for line in res.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            val = int(tok)
                            if val > 0:
                                trues.add(val)
                cand = sorted([[b, p] for (b, p), vid in var_id.items() if vid in trues])
                found_weight = validate_witness_core(shifts, Z, layers, core_cols, block_ids[b0_idx:], W, cand, expected_b0=b0)
                found_witness = cand
                b0_records.append({
                    "b0": b0,
                    "status": "SAT_WITNESS_VERIFIED",
                    "nvars": nvars,
                    "nclauses": len(clauses),
                    "cnf_sha256": cnf_sha,
                    "witness_weight": found_weight,
                    "elapsed_sec": round(dt_sat, 4),
                })
                if not keep_dir:
                    os.remove(cnf_path)
                    if os.path.exists(lrat_path):
                        os.remove(lrat_path)
                break
            else:
                raise RuntimeError(f"CaDiCaL unexpected rc={res.returncode} on b0={b0}: {res.stderr.strip()}")
    finally:
        if ctx is not None:
            ctx.cleanup()

    elapsed = round(time.monotonic() - t0, 4)
    is_unsat = (found_witness is None)
    if is_unsat:
        if len(block_ids) == 0 or len(b0_records) != len(block_ids):
            raise RuntimeError(f"Incomplete UNSAT branch inventory: {len(b0_records)}/{len(block_ids)}")
    return {
        "receipt_type": "prover_b1_lrat",
        "prover": "Prover_B1_SAT_CaDiCaL_LRAT",
        "bg": bg,
        "ls": ls,
        "Z": Z,
        "layers": layers,
        "W": W,
        "subcols": list(subcols_list),
        "data_sha256": sha256_file(csv_path),
        "status": "UNSAT_ALL_LRAT_VERIFIED" if is_unsat else "SAT_WITNESS_FOUND",
        "proved_lb": (W + 1) if is_unsat else None,
        "witness_weight": found_weight,
        "witness_core": found_witness,
        "elapsed_sec": elapsed,
        "b0_results": b0_records,
    }


def main():
    ap = argparse.ArgumentParser(description="Independent SAT + LRAT lower-bound prover (Prover B1)")
    ap.add_argument("--data", default="data")
    ap.add_argument("--bg", type=int, required=True)
    ap.add_argument("--ls", type=int, required=True)
    ap.add_argument("--Z", type=int, required=True)
    ap.add_argument("--layers", type=int, default=4)
    ap.add_argument("--W", type=int, required=True)
    ap.add_argument("--subcols", default="")
    ap.add_argument("--cadical", default="")
    ap.add_argument("--lrat-check", default="")
    ap.add_argument("--keep-dir", default="")
    ap.add_argument("--json-out", default="")
    args = ap.parse_args()

    try:
        validate_b1_params(args.bg, args.ls, args.Z, args.layers, args.W)
    except ValueError as e:
        sys.stderr.write(f"ERROR: {e}\n")
        sys.exit(2)

    core_cols = 26 if args.bg == 1 else 14
    try:
        subcols = parse_subcols(args.subcols, core_cols)
    except ValueError as e:
        sys.stderr.write(f"ERROR: {e}\n")
        sys.exit(2)

    cadical_bin = resolve_executable(args.cadical, "cadical")
    lrat_bin = resolve_executable(args.lrat_check, "lrat-check")
    if not cadical_bin:
        sys.stderr.write(f"ERROR: cadical executable not found ({args.cadical or 'PATH'})\n")
        sys.exit(2)
    if not lrat_bin:
        sys.stderr.write(f"ERROR: lrat-check executable not found ({args.lrat_check or 'PATH'})\n")
        sys.exit(2)

    out = run_sat_lrat(args.data, args.bg, args.ls, args.Z, args.layers, args.W,
                       subcols, cadical_bin, lrat_bin, args.keep_dir)
    print(f"[SAT+LRAT] BG{args.bg} E[{args.layers}] ls={args.ls} Z={args.Z} W={args.W} -> {out['status']} "
          f"({len(out['b0_results'])} branches, {out['elapsed_sec']}s)")
    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(out, f, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
