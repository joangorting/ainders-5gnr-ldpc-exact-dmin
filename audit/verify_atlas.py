#!/usr/bin/env python3
"""
Layer 3 Independent Exact Auditor, Static Receipt Validator, Live Replay Harness,
and Production-Path Adversarial Tamper-Rejection Suite for the 3GPP 5G NR
(ETSI TS 138 212 V17.3.0) BG1 & BG2 Minimum Distance Atlas.

Design guarantees:
  - Requires Python 3.10+ (standard library only for static audit; external
    `lrat-check` and `cadical` resolved via PATH or explicit flags for live
    LRAT controls and `--replay-lrat`; native prover binaries for `--replay-native`).
  - ZERO acceptance-critical `assert` statements (AST-verified): behaves
    identically under `python3 -B` and `python3 -O -B`.
  - Clearly distinguishes static certificate/witness/integrity validation from
    live native search replay (`--replay-native`) and live SAT/LRAT proof
    regeneration (`--replay-lrat`).
  - Strict duplicate-key JSON parsing, closed variant-specific receipt schemas,
    exact recomputed CNF dimensions and `cnf_sha256` across all 178 LRAT
    branches, distinct compiler-identity checks, exact Lean theorem-declaration
    and axiom-directive parsing, 102/102 puncturing-injectivity verification,
    and production-path adversarial tamper controls with positive controls.

Author: Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark
License: MIT
"""

import argparse
import copy
import csv
import glob
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

EXPECTED_DATA_SHA = {
    "bg1_ts38212_v1730.csv": "030ba358f004e298f33d779f499352ce67cdb81a1f3eabf2e6d8ba29e2e0add9",
    "bg2_ts38212_v1730.csv": "c8aa281bb139fe72d0160e2575a84aa33ce13d973bb38a5cac75df261a3671e1",
    "lifting_sets_ts38212_v1730.json": "a62d0d52a0f29d1e3b6f521466ec8c379c1a673dc59bf3cbb67d9145c8720f8e",
}

Z_MAX = {0: 256, 1: 384, 2: 320, 3: 224, 4: 288, 5: 352, 6: 208, 7: 240}
S7_COLS = [4, 7, 8, 14, 17, 24, 25]
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"

REQUIRED_LEAN_FILES = [
    "lean-toolchain",
    "LDPC5G.lean",
    "CheckAxioms.lean",
    "LDPC5G/Core.lean",
    "LDPC5G/Theorems.lean",
    "LDPC5G/Witnesses.lean",
    "theorems_manifest.json",
    "lakefile.toml",
    "lake-manifest.json",
]


EXPECTED_CORE_SIGNATURES = {
    "LDPC5G.sparse_check_sound": "{m n Z : Nat} (table : Fin m → List (Nat × Nat)) (hZ : 0 < Z) (L : List (Nat × Nat)) (hval : validSupport n Z L = true) (hsyn : checkAllRowsSparse table Z L = true) : IsCodeword (qcFromTable (n := n) (Z := Z) table) hZ (ofSupport n Z L)",
    "LDPC5G.hammingWeight_ofSupport": "{n Z : Nat} (L : List (Nat × Nat)) (hval : validSupport n Z L = true) : hammingWeight (ofSupport n Z L) = L.length",
    "LDPC5G.puncWeight_ofSupport": "{n Z : Nat} (L : List (Nat × Nat)) (hval : validSupport n Z L = true) : puncWeight (ofSupport n Z L) = (L.filter (fun p => 2 ≤ p.1)).length",
    "LDPC5G.cyclic_shift_codeword": "{m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z) (k : Nat) (c : Codeword n Z) : IsCodeword H hZ c ↔ IsCodeword H hZ (shiftCodeword hZ k c)",
    "LDPC5G.cyclic_shift_hammingWeight": "{n Z : Nat} (hZ : 0 < Z) (k : Nat) (c : Codeword n Z) : hammingWeight (shiftCodeword hZ k c) = hammingWeight c",
    "LDPC5G.cyclic_shift_puncWeight": "{n Z : Nat} (hZ : 0 < Z) (k : Nat) (c : Codeword n Z) : puncWeight (shiftCodeword hZ k c) = puncWeight c",
    "LDPC5G.wlog_canonical_representative": "{m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z) (c : Codeword n Z) (hc : IsCodeword H hZ c) (hw : 0 < hammingWeight c) : ∃ (b0 : Fin n) (k : Fin Z) (c' : Codeword n Z), c' = shiftCodeword hZ k.val c ∧ IsCodeword H hZ c' ∧ hammingWeight c' = hammingWeight c ∧ puncWeight c' = puncWeight c ∧ c' b0 ⟨0, hZ⟩ ≠ 0 ∧ (∀ (j : Fin n), j.val < b0.val → ∀ (p : Fin Z), c' j p = 0)",
    "LDPC5G.layer_extension_monotonicity": "{m1 n1 e Z : Nat} (hZ : 0 < Z) (Hcore : QCMatrix m1 n1 Z) (Hext : QCMatrix (m1 + e) (n1 + e) Z) (hext : IsLayerExtension Hcore Hext) (c : Codeword (n1 + e) Z) (hc : IsCodeword Hext hZ c) (hw : 0 < hammingWeight c) : IsCodeword Hcore hZ (projectCore c) ∧ 0 < hammingWeight (projectCore c) ∧ hammingWeight (projectCore c) ≤ hammingWeight c ∧ puncWeight (projectCore c) ≤ puncWeight c",
    "LDPC5G.punctured_layer_extension_monotonicity": "{m1 n1 e Z : Nat} (hZ : 0 < Z) (Hcore : QCMatrix m1 n1 Z) (Hext : QCMatrix (m1 + e) (n1 + e) Z) (hext : IsLayerExtension Hcore Hext) (hinj : PuncturedInjective Hcore hZ) (c : Codeword (n1 + e) Z) (hc : IsCodeword Hext hZ c) (hw : 0 < hammingWeight c) : IsCodeword Hcore hZ (projectCore c) ∧ 0 < puncWeight (projectCore c) ∧ puncWeight (projectCore c) ≤ puncWeight c",
    "LDPC5G.punctured_weight_bounds": "{n Z : Nat} (c : Codeword n Z) : puncWeight c ≤ hammingWeight c ∧ hammingWeight c ≤ puncWeight c + 2 * Z",
    "LDPC5G.modular_reduction_sound": "{m n q Z' : Nat} (hq : 0 < q) (hZ' : 0 < Z') (shift : Fin m → Fin n → Option Nat) (c : Codeword n (q * Z')) (hc : IsCodeword ⟨shift⟩ (Nat.mul_pos hq hZ') c) : IsCodeword ⟨shift⟩ hZ' (foldCodeword hq hZ' c) ∧ hammingWeight (foldCodeword hq hZ' c) ≤ hammingWeight c ∧ puncWeight (foldCodeword hq hZ' c) ≤ puncWeight c",
    "LDPC5G.doubling_distance_monotonicity": "{m n Z' : Nat} (hZ' : 0 < Z') (shift : Fin m → Fin n → Option Nat) (c : Codeword n (2 * Z')) (hc : IsCodeword ⟨shift⟩ (Nat.mul_pos (by omega : 0 < 2) hZ') c) : (0 < hammingWeight c → ∃ u : Codeword n Z', IsCodeword ⟨shift⟩ hZ' u ∧ 0 < hammingWeight u ∧ hammingWeight u ≤ hammingWeight c ∧ puncWeight u ≤ puncWeight c) ∧ ((∀ v : Codeword n Z', IsCodeword ⟨shift⟩ hZ' v → puncWeight v = 0 → ∀ j t', v j t' = 0) → 0 < puncWeight c → ∃ u : Codeword n Z', IsCodeword ⟨shift⟩ hZ' u ∧ 0 < puncWeight u ∧ puncWeight u ≤ puncWeight c)",
}
MAX_PROVER_A_W = 32

EXPECTED_CORE_THEOREMS = [
    "LDPC5G.sparse_check_sound",
    "LDPC5G.hammingWeight_ofSupport",
    "LDPC5G.puncWeight_ofSupport",
    "LDPC5G.cyclic_shift_codeword",
    "LDPC5G.cyclic_shift_hammingWeight",
    "LDPC5G.cyclic_shift_puncWeight",
    "LDPC5G.wlog_canonical_representative",
    "LDPC5G.layer_extension_monotonicity",
    "LDPC5G.punctured_layer_extension_monotonicity",
    "LDPC5G.punctured_weight_bounds",
    "LDPC5G.modular_reduction_sound",
    "LDPC5G.doubling_distance_monotonicity",
]

EXPECTED_WITNESS_THEOREMS = [
    "LDPC5G.Witnesses.bg1_ls1_Z384_E4_wt11",
    "LDPC5G.Witnesses.bg1_ls1_Z384_E5_wt11",
    "LDPC5G.Witnesses.bg1_ls1_Z384_E6_wt13",
    "LDPC5G.Witnesses.bg1_ls1_Z384_E4_punc10",
    "LDPC5G.Witnesses.bg1_ls1_Z384_E5_punc11",
    "LDPC5G.Witnesses.bg1_ls1_Z192_E4_wt10",
    "LDPC5G.Witnesses.bg1_ls1_Z192_E6_wt10",
    "LDPC5G.Witnesses.bg1_ls1_Z192_puncE4_wt9",
    "LDPC5G.Witnesses.bg1_ls1_Z48_puncE4_wt5_erratum2",
    "LDPC5G.Witnesses.bg1_ls1_Z48_S7_exact",
    "LDPC5G.Witnesses.bg1_ls1_Z192_S7_exact",
    "LDPC5G.Witnesses.bg1_ls1_Z384_S7_exact",
    "LDPC5G.Witnesses.bg1_ls0_Z256_E4_exact",
    "LDPC5G.Witnesses.bg1_ls3_Z224_E4_exact",
    "LDPC5G.Witnesses.bg1_ls4_Z288_E4_exact",
    "LDPC5G.Witnesses.bg1_ls5_Z352_E4_exact",
    "LDPC5G.Witnesses.bg1_ls6_Z208_E4_exact",
    "LDPC5G.Witnesses.bg1_ls2_Z320_E6_wt12_gsi",
    "LDPC5G.Witnesses.bg1_ls6_Z208_E6_wt10_gsi",
    "LDPC5G.Witnesses.bg1_ls7_Z240_E6_wt12_gsi",
] + [
    f"LDPC5G.Witnesses.bg2_ls{ls}_Z{Z_MAX[ls]}_{tag}_exact"
    for ls in range(8)
    for tag in ("E4", "puncE4", "E5", "E6", "E7")
]

EXPECTED_DUPLICATE_WITNESS_GROUPS = [
    ["LDPC5G.Witnesses.bg2_ls2_Z320_E4_exact", "LDPC5G.Witnesses.bg2_ls2_Z320_puncE4_exact"],
    ["LDPC5G.Witnesses.bg2_ls7_Z240_E4_exact", "LDPC5G.Witnesses.bg2_ls7_Z240_puncE4_exact"],
]

DUAL_COMPILER_PAIRS = [
    ("proverA_llvm23_bg1_ls1_Z384_W10", "bg1_ls1_Z384_E4", 10),
    ("proverA_llvm23_bg1_ls1_Z192_W9", "bg1_ls1_Z192_E4", 9),
    ("proverA_llvm23_bg1_S7_Z192_W13", "bg1_ls1_Z192_S7", 13),
    ("proverA_llvm23_bg2_ls1_Z384_E6_W11", "bg2_ls1_Z384_E6", 11),
]

PROVER_A_KEYS = {
    "receipt_type", "bg", "mode", "layers", "ls", "Z", "compiler", "subcols",
    "d_core_assumption", "search_wmin", "search_wmax", "lower_bound_proved",
    "proved_lb", "witness_weight", "exact_d", "witness_core", "witness_audit", "steps",
}
PROVER_A_STEP_KEYS = {
    "w", "found", "expected_branches", "completed_branches", "nodes", "elapsed_sec", "nodes_per_b0",
}
COMPOSITE_EXACT_KEYS = {
    "receipt_type", "bg", "mode", "layers", "ls", "Z", "subcols",
    "lower_bound_receipt", "proved_lb", "witness_weight", "punc_weight",
    "exact_d", "witness_source", "witness_core", "witness_audit",
}
WITNESS_ONLY_KEYS = {
    "receipt_type", "bg", "mode", "layers", "ls", "Z", "subcols",
    "witness_source", "witness_weight", "punc_weight", "witness_core", "witness_audit",
}
PROVER_B1_KEYS = {
    "receipt_type", "prover", "bg", "ls", "Z", "layers", "W", "subcols",
    "data_sha256", "status", "proved_lb", "witness_weight", "witness_core",
    "elapsed_sec", "b0_results",
}
PROVER_B1_BRANCH_KEYS = {
    "b0", "status", "nvars", "nclauses", "cnf_sha256", "lrat_bytes", "lrat_sha256", "elapsed_sec",
}
PROVER_B2_KEYS = {
    "receipt_type", "prover", "compiler", "bg", "ls", "Z", "layers", "mode",
    "subcols", "d_core_assumption", "W", "expected_branches", "completed_branches",
    "found", "lower_bound_proved", "proved_lb", "witness_weight",
    "total_nodes", "elapsed_sec", "nodes_per_b0", "witness_core",
}
WITNESS_AUDIT_KEYS = {
    "syn_core_ok",
    "wt_core", "punc_core",
    "wt_e5", "punc_e5",
    "wt_e6", "punc_e6",
    "wt_e7", "punc_e7",
    "wt_e8", "punc_e8",
    "wt_full", "punc_full",
}
AUDIT_RECEIPT_KEYS = {
    "tables_verified", "macwilliams_z3",
    "prover_a_search_receipts", "composite_exact_receipts", "witness_only_receipts",
    "witnesses_verified", "dual_compiler_matches",
    "lrat_suites_metadata_checked", "lrat_branches_cnf_recomputed",
    "b2_metadata_checked", "lean_declared_theorems", "lean_distinct_witness_pairs",
    "tamper_controls_rejected", "tamper_controls_total",
    "live_native_replayed_a", "live_native_replayed_b2",
    "live_lrat_replayed_suites", "live_lrat_replayed_branches",
    "replay_config", "python_debug_flag", "status",
}
REPLAY_CONFIG_KEYS = {
    "replay_native", "replay_max_nodes", "replay_lrat", "replay_lrat_max_Z",
    "lrat_check_enabled", "cadical_enabled",
}
TAMPER_BASE_COUNT = 195
EXPECTED_NDJSON_SHA256 = "553441ebb5151f3bf06cfa89fdb8966ba2c1b57b034d212562bd0901e2159416"
EXPECTED_NANODA_DECL_COUNT = 6430
EXPECTED_CON_RON_DECL_COUNT = 5853
EXPECTED_CON_RON_DIAG = "con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)"
EXPECTED_LEAN_MODULES = {
    "LDPC5G.lean",
    "CheckAxioms.lean",
    "LDPC5G/Core.lean",
    "LDPC5G/Theorems.lean",
    "LDPC5G/Witnesses.lean",
}
EXPECTED_STRUCTURAL_SHA256 = {
    "LDPC5G/Core.lean": "1e9793864b0b71c7b94238a1d2cb105b92a488d21f03e80d65a77efff68eff84",
    "LDPC5G/Theorems.lean": "15f2c656edd2de5038c7cbfe61f0cf33350f09e0550768f1330f96c2dfafce52",
}
EXPECTED_Z384_E7_TO_E23_UB = [15, 16, 19, 20, 21, 24, 25, 26, 27, 31, 32, 32, 33, 35, 36, 37, 38]

EXPECTED_CORE_ALL_THEOREM_LEMMAS = [
    ("lemma", "mod_add_shift_iff"),
    ("lemma", "zmod2_cast_nat_eq_zero_iff"),
    ("lemma", "countNat_eq_zero_of_not_mem"),
    ("lemma", "allEvenCounts_spec"),
    ("lemma", "checkRow_ofSupport_eq_count"),
    ("theorem", "sparse_check_sound"),
    ("theorem", "hammingWeight_ofSupport"),
    ("theorem", "puncWeight_ofSupport"),
]
EXPECTED_THEOREMS_ALL_THEOREM_LEMMAS = [
    ("lemma", "mul_add_lt"),
    ("lemma", "sum_rot_block"),
    ("theorem", "cyclic_shift_codeword"),
    ("theorem", "cyclic_shift_hammingWeight"),
    ("theorem", "cyclic_shift_puncWeight"),
    ("lemma", "exists_nonzero_of_hammingWeight_pos"),
    ("theorem", "wlog_canonical_representative"),
    ("theorem", "layer_extension_monotonicity"),
    ("theorem", "punctured_layer_extension_monotonicity"),
    ("theorem", "punctured_weight_bounds"),
    ("theorem", "modular_reduction_sound"),
    ("theorem", "doubling_distance_monotonicity"),
]
EXPECTED_CORE_COL0_PREFIXES = [
    "module",
    "public import Mathlib.Data.ZMod.Basic",
    "public import Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "public import Mathlib.Data.Fintype.BigOperators",
    "@[expose] public section",
    "namespace LDPC5G",
    "structure QCMatrix ",
    "abbrev Codeword ",
    "def checkRow ",
    "def IsCodeword ",
    "def bitWeight ",
    "def hammingWeight ",
    "def puncWeight ",
    "def shiftCodeword ",
    "def ofSupport ",
    "def countNat ",
    "def allEvenCounts ",
    "def lookupShift ",
    "def qcFromTable ",
    "def hitChecks ",
    "def validSupport ",
    "def checkRowSparse ",
    "def checkAllRowsSparse ",
    "lemma mod_add_shift_iff ",
    "lemma zmod2_cast_nat_eq_zero_iff ",
    "lemma countNat_eq_zero_of_not_mem ",
    "lemma allEvenCounts_spec ",
    "lemma checkRow_ofSupport_eq_count ",
    "theorem sparse_check_sound ",
    "theorem hammingWeight_ofSupport ",
    "theorem puncWeight_ofSupport ",
    "end LDPC5G",
    "end",
]
EXPECTED_THEOREMS_COL0_PREFIXES = [
    "module",
    "public import LDPC5G.Core",
    "public import Mathlib.Algebra.BigOperators.Fin",
    "@[expose] public section",
    "namespace LDPC5G",
    "lemma mul_add_lt ",
    "def rotEquiv ",
    "lemma sum_rot_block ",
    "theorem cyclic_shift_codeword ",
    "theorem cyclic_shift_hammingWeight ",
    "theorem cyclic_shift_puncWeight ",
    "lemma exists_nonzero_of_hammingWeight_pos ",
    "theorem wlog_canonical_representative ",
    "structure IsLayerExtension ",
    "def projectCore ",
    "theorem layer_extension_monotonicity ",
    "def PuncturedInjective ",
    "theorem punctured_layer_extension_monotonicity ",
    "theorem punctured_weight_bounds ",
    "def foldCodeword ",
    "theorem modular_reduction_sound ",
    "theorem doubling_distance_monotonicity ",
    "end LDPC5G",
    "end",
]
TAMPER_LRAT_DELTA = 6
TAMPER_CADICAL_DELTA = 6
LRAT_ALLOWED_LINE_PATTERNS = (
    re.compile(r"^c VERIFIED$"),
    re.compile(r"^s VERIFIED$"),
    re.compile(r"^c parsed a formula with \d+ variables and \d+ clauses$"),
    re.compile(r"^c allocated(?: \d+)+$"),
    re.compile(r"^c Added clauses = \d+\. Deleted clauses = \d+\. Max live clauses = \d+$"),
    re.compile(r"^c verification time = \d+(?:\.\d+)? secs$"),
)


class AuditError(Exception):
    """Unconditional audit failure (never disabled by python -O)."""


def require(cond, msg):
    if not cond:
        raise AuditError(msg)


def is_strict_int(v):
    return type(v) is int


def is_nonneg_finite_number(v):
    return (type(v) is int or type(v) is float) and math.isfinite(v) and v >= 0


def is_hex64(s):
    return isinstance(s, str) and len(s) == 64 and all(c in "0123456789abcdef" for c in s)


def load_json_strict(path):
    """Parse strict RFC 8259 JSON, rejecting duplicate keys and nonstandard constants (NaN/Infinity)."""
    require(os.path.isfile(path), f"Missing JSON file: {path}")

    def no_dups(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise AuditError(f"Duplicate JSON key {k!r} in {os.path.basename(path)}")
            obj[k] = v
        return obj

    def reject_constant(tok):
        raise AuditError(f"Nonstandard JSON constant {tok!r} in {os.path.basename(path)}")

    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f, object_pairs_hook=no_dups, parse_constant=reject_constant)
    except AuditError:
        raise
    except Exception as exc:
        raise AuditError(f"Malformed JSON in {path}: {exc}") from exc


def resolve_executable(name_or_path):
    if not name_or_path:
        return None
    expanded = os.path.expanduser(name_or_path)
    if os.path.isfile(expanded) and os.access(expanded, os.X_OK):
        return os.path.abspath(expanded)
    found = shutil.which(name_or_path)
    if found:
        return os.path.abspath(found)
    return None


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_b1_module(root_dir):
    b1_path = os.path.join(root_dir, "prover_b/sat_lrat_prover.py")
    require(os.path.isfile(b1_path), f"Missing Prover B1 module: {b1_path}")
    spec = importlib.util.spec_from_file_location("prod_sat_lrat_prover", b1_path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, b1_path


def load_table(csv_path, bg_id):
    require(os.path.isfile(csv_path), f"Missing standard CSV table: {csv_path}")
    entries = {}
    with open(csv_path, newline="") as f:
        reader = csv.DictReader(f)
        req_cols = ["row", "col"] + [f"ls{i}" for i in range(8)]
        require(reader.fieldnames == req_cols, f"Unexpected CSV header in {csv_path}: {reader.fieldnames}")
        for r in reader:
            row = int(r["row"])
            col = int(r["col"])
            shifts = [int(r[f"ls{i}"]) for i in range(8)]
            require((row, col) not in entries, f"Duplicate entry ({row},{col}) in BG{bg_id}")
            for ls_i, sh in enumerate(shifts):
                require(0 <= sh < Z_MAX[ls_i], f"Out-of-range shift {sh} at ({row},{col}) ls{ls_i}")
            entries[(row, col)] = shifts
    exp_nnz = 316 if bg_id == 1 else 197
    max_r = 46 if bg_id == 1 else 42
    k_b = 22 if bg_id == 1 else 10
    require(len(entries) == exp_nnz, f"BG{bg_id} entry count {len(entries)} != {exp_nnz}")
    for (r, c) in entries:
        require(0 <= r < max_r and 0 <= c < k_b + max_r, f"BG{bg_id} coordinate out of range ({r},{c})")
    for er in range(4, max_r):
        diag_col = k_b + er
        require((er, diag_col) in entries, f"BG{bg_id} missing extension diagonal ({er},{diag_col})")
        require(entries[(er, diag_col)] == [0] * 8, f"BG{bg_id} non-zero diagonal shift at ({er},{diag_col})")
        for (rr, cc) in entries:
            if rr < 4 and cc == diag_col:
                raise AuditError(f"BG{bg_id} forbidden top-right entry ({rr},{cc})")
    return entries


def verify_lifting_sets(json_path):
    doc = load_json_strict(json_path)
    require(isinstance(doc, dict) and "lifting_sets" in doc, "Malformed lifting_sets JSON")
    ls_map = doc["lifting_sets"]
    require(isinstance(ls_map, dict) and set(ls_map.keys()) == {str(i) for i in range(8)},
            f"lifting_sets must define exact keys 0..7")
    total_z = 0
    for i in range(8):
        zs = ls_map[str(i)]
        require(isinstance(zs, list) and len(zs) > 0, f"Empty lifting set {i}")
        for z in zs:
            require(is_strict_int(z) and z > 0, f"Invalid lifting size {z!r} in ls={i}")
        require(len(set(zs)) == len(zs), f"Duplicate lifting sizes in ls={i}")
        require(max(zs) == Z_MAX[i], f"Unexpected Z_max {max(zs)} != {Z_MAX[i]} in ls={i}")
        total_z += len(zs)
    require(total_z == 51, f"Expected 51 standardized lifting sizes, got {total_z}")
    return ls_map


def verify_puncturing_injectivity_all102(bg1, bg2, ls_map):
    checked = 0
    for bg_id, tbl in ((1, bg1), (2, bg2)):
        for ls in range(8):
            for Z in ls_map[str(ls)]:
                rows = [0] * (4 * Z)
                for (r, c), shifts in tbl.items():
                    if r < 4 and c < 2:
                        sh = shifts[ls] % Z
                        for t in range(Z):
                            col_bit = c * Z + ((t + sh) % Z)
                            rows[r * Z + t] ^= (1 << col_bit)
                basis = {}
                for row_mask in rows:
                    x = row_mask
                    while x:
                        piv = x.bit_length() - 1
                        if piv in basis:
                            x ^= basis[piv]
                        else:
                            basis[piv] = x
                            break
                require(len(basis) == 2 * Z,
                        f"Puncturing NOT injective on BG{bg_id} ls={ls} Z={Z}: rank={len(basis)} != {2*Z}")
                checked += 1
    require(checked == 102, f"Expected 102 injectivity checks, ran {checked}")
    return checked


def verify_data_dir(data_dir):
    for fn, exp_sha in EXPECTED_DATA_SHA.items():
        fp = os.path.join(data_dir, fn)
        require(os.path.isfile(fp), f"Missing required data file: {fn}")
        got = sha256_file(fp)
        require(got == exp_sha, f"SHA-256 mismatch for {fn}: {got} != {exp_sha}")
    bg1 = load_table(os.path.join(data_dir, "bg1_ts38212_v1730.csv"), 1)
    bg2 = load_table(os.path.join(data_dir, "bg2_ts38212_v1730.csv"), 2)
    ls_map = verify_lifting_sets(os.path.join(data_dir, "lifting_sets_ts38212_v1730.json"))
    inj_count = verify_puncturing_injectivity_all102(bg1, bg2, ls_map)
    return bg1, bg2, ls_map, inj_count


def verify_witness(tbl, bg_id, ls, Z, witness, expected_subcols=None, layers=4):
    """Independently verify codeword parity equations across all 46/42 rows and compute exact weight at `layers`."""
    require(is_strict_int(bg_id) and bg_id in (1, 2), f"Invalid bg_id (must be strict int 1 or 2): {bg_id!r}")
    require(is_strict_int(ls) and 0 <= ls <= 7, f"Invalid ls {ls!r}")
    require(is_strict_int(Z) and Z > 0, f"Invalid Z {Z!r}")
    max_r = 46 if bg_id == 1 else 42
    require(is_strict_int(layers) and 4 <= layers <= max_r, f"Invalid layers {layers!r}")
    require(isinstance(witness, list) and len(witness) > 0, "Witness must be a non-empty list")

    k_b = 22 if bg_id == 1 else 10
    n_core = k_b + 4
    if expected_subcols is not None:
        require(isinstance(expected_subcols, (list, tuple, set)) and all(is_strict_int(x) and 0 <= x < n_core for x in expected_subcols),
                f"Invalid expected_subcols (must be strict ints in 0..{n_core - 1}): {expected_subcols!r}")
    sub_set = set(expected_subcols) if expected_subcols else None
    seen = set()
    for item in witness:
        require(isinstance(item, (list, tuple)) and len(item) == 2, f"Malformed witness coordinate {item!r}")
        b, p = item[0], item[1]
        require(is_strict_int(b) and is_strict_int(p), f"Non-integer witness coordinate ({b!r}, {p!r})")
        require(0 <= b < n_core and 0 <= p < Z, f"Out-of-range witness coordinate ({b}, {p})")
        if sub_set is not None:
            require(b in sub_set, f"Witness block {b} outside restricted subcols {sorted(sub_set)}")
        require((b, p) not in seen, f"Duplicate witness coordinate ({b}, {p})")
        seen.add((b, p))

    by_col = {}
    for (r, c), shifts in tbl.items():
        if c < n_core:
            by_col.setdefault(c, []).append((r, shifts[ls] % Z))

    syn_rows = [set() for _ in range(max_r)]
    for b, p in seen:
        for r, sh in by_col.get(b, ()):
            t = (p - sh) % Z
            if t in syn_rows[r]:
                syn_rows[r].remove(t)
            else:
                syn_rows[r].add(t)

    for r in range(4):
        require(len(syn_rows[r]) == 0, f"Core parity-check failure on row {r} (unsat={len(syn_rows[r])})")

    wt_core = len(seen)
    punc_core = sum(1 for b, _ in seen if b >= 2)
    ext_counts = [len(syn_rows[r]) for r in range(4, max_r)]
    wt_e5 = wt_core + ext_counts[0]
    punc_e5 = punc_core + ext_counts[0]
    wt_e6 = wt_e5 + ext_counts[1]
    punc_e6 = punc_e5 + ext_counts[1]
    wt_e7 = wt_e6 + ext_counts[2]
    punc_e7 = punc_e6 + ext_counts[2]
    wt_e8 = wt_e7 + ext_counts[3]
    punc_e8 = punc_e7 + ext_counts[3]
    wt_at_layers = wt_core + sum(ext_counts[:layers - 4])
    punc_at_layers = punc_core + sum(ext_counts[:layers - 4])
    wt_full = wt_core + sum(ext_counts)
    punc_full = punc_core + sum(ext_counts)
    return {
        "syn_core_ok": True,
        "wt_core": wt_core, "punc_core": punc_core,
        "wt_e5": wt_e5, "punc_e5": punc_e5,
        "wt_e6": wt_e6, "punc_e6": punc_e6,
        "wt_e7": wt_e7, "punc_e7": punc_e7,
        "wt_e8": wt_e8, "punc_e8": punc_e8,
        "wt_at_layers": wt_at_layers, "punc_at_layers": punc_at_layers,
        "wt_e7_to_e23": [wt_core + sum(ext_counts[:j - 4]) for j in range(7, 24)] if bg_id == 1 else [],
        "wt_full": wt_full, "punc_full": punc_full,
    }


def verify_macwilliams_z3(bg1):
    from math import comb

    def build_H(layers, punc=False):
        Z = 3
        n = (22 + layers) * Z
        rows = []
        for r in range(layers):
            for t in range(Z):
                mask = 0
                for c in range(22 + layers):
                    if (r, c) in bg1:
                        sh = bg1[(r, c)][1] % Z
                        mask ^= (1 << (c * Z + (t + sh) % Z))
                rows.append(mask)
        if not punc:
            return rows, n
        m = len(rows)
        used = set()
        for col in range(2 * Z):
            piv = next((i for i in range(m) if i not in used and ((rows[i] >> col) & 1)), -1)
            require(piv >= 0, "MacWilliams Z=3 elimination failed")
            used.add(piv)
            for i in range(m):
                if i != piv and ((rows[i] >> col) & 1):
                    rows[i] ^= rows[piv]
        rem = [rows[i] >> (2 * Z) for i in range(m) if i not in used]
        return rem, n - 2 * Z

    def exact_A1_to_6(rows, n):
        m = len(rows)
        B = [0] * (n + 1)
        cur = 0
        B[0] = 1
        for step in range(1, 1 << m):
            bit = (step & -step).bit_length() - 1
            cur ^= rows[bit]
            B[cur.bit_count()] += 1
        A = []
        denom = 1 << m
        for w in range(1, 7):
            num = 0
            for j, bj in enumerate(B):
                if bj == 0:
                    continue
                kw = 0
                for s in range(0, min(w, j) + 1):
                    if w - s <= n - j:
                        term = comb(j, s) * comb(n - j, w - s)
                        kw += (-term if (s & 1) else term)
                num += bj * kw
            require(num % denom == 0, f"MacWilliams non-integer at w={w}")
            A.append(num // denom)
        return A

    r4, n4 = build_H(4, False)
    r6, n6 = build_H(6, False)
    rp, np_ = build_H(4, True)
    a_e4 = exact_A1_to_6(r4, n4)
    a_e6 = exact_A1_to_6(r6, n6)
    ap_e4 = exact_A1_to_6(rp, np_)
    require(a_e4 == [0, 9, 24, 738, 5673, 74909], f"Unexpected C(E[4],3): {a_e4}")
    require(a_e6 == [0, 9, 6, 297, 1317, 21895], f"Unexpected C(E[6],3): {a_e6}")
    require(ap_e4 == [0, 45, 968, 15852, 218232, 2442557], f"Unexpected C'(E[4],3): {ap_e4}")
    return {"C_E4_3": a_e4, "C_E6_3": a_e6, "Cp_E4_3": ap_e4}


def verify_lrat_checker_output(returncode, stdout, stderr):
    """Strict allowlist LRAT checker verdict grammar rejecting conflicting or unrecognized status lines."""
    require(returncode == 0, f"LRAT proof rejected (rc={returncode})")
    require(not (stderr or "").strip(), f"LRAT proof rejected (unexpected stderr={stderr!r})")
    lines = [" ".join(ln.strip().split()) for ln in (stdout or "").splitlines() if ln.strip()]
    require(len(lines) > 0, "LRAT proof rejected (empty stdout)")
    has_affirmative = False
    for line in lines:
        if not any(pat.match(line) for pat in LRAT_ALLOWED_LINE_PATTERNS):
            raise AuditError(f"LRAT proof rejected (unrecognized or conflicting status line: {line!r})")
        if line in ("c VERIFIED", "s VERIFIED"):
            has_affirmative = True
    require(has_affirmative, "LRAT proof rejected (missing affirmative VERIFIED verdict)")


def expected_branch_count(bg, mode, subcols):
    if subcols:
        return len(subcols)
    k_b = 22 if bg == 1 else 10
    return (k_b + 2) if mode == "punc" else (k_b + 4)


def verify_d_core_assumption(key, doc, verified_d_core_map):
    require("d_core_assumption" in doc and is_strict_int(doc["d_core_assumption"]),
            f"{key}: missing or non-int d_core_assumption")
    dc = doc["d_core_assumption"]
    require(dc >= 0, f"{key}: negative d_core_assumption={dc}")
    if doc["layers"] == 4:
        require(dc == 0, f"{key}: layers==4 must have d_core_assumption==0, got {dc}")
    elif dc > 0:
        core_key = (doc["bg"], doc["ls"], doc["Z"])
        require(core_key in verified_d_core_map,
                f"{key}: d_core_assumption={dc} has no verified E[4] core distance for {core_key}")
        max_allowed = verified_d_core_map[core_key]
        require(dc <= max_allowed,
                f"{key}: inadmissible d_core_assumption={dc} exceeds verified d_core={max_allowed}")


def check_witness_audit_fields(key, wa, aud):
    require(isinstance(wa, dict) and set(wa.keys()) == WITNESS_AUDIT_KEYS,
            f"{key}: closed witness_audit schema violation; unexpected={sorted(set(wa.keys()) - WITNESS_AUDIT_KEYS) if isinstance(wa, dict) else 'non-dict'} missing={sorted(WITNESS_AUDIT_KEYS - set(wa.keys())) if isinstance(wa, dict) else 'non-dict'}")
    require(wa["syn_core_ok"] is True, f"{key}: witness_audit.syn_core_ok must be true")
    for fld in ("wt_core", "punc_core", "wt_e5", "punc_e5", "wt_e6", "punc_e6",
                "wt_e7", "punc_e7", "wt_e8", "punc_e8", "wt_full", "punc_full"):
        require(is_strict_int(wa[fld]) and wa[fld] == aud[fld],
                f"{key}: witness_audit.{fld}={wa[fld]!r} != verified {aud[fld]}")


def check_unsat_witness_audit_placeholder(key, wa):
    require(isinstance(wa, dict) and set(wa.keys()) == WITNESS_AUDIT_KEYS,
            f"{key}: closed UNSAT witness_audit schema violation")
    require(wa["syn_core_ok"] is False,
            f"{key}: UNSAT receipt witness_audit.syn_core_ok must be false")
    for fld in ("wt_core", "punc_core", "wt_e5", "punc_e5", "wt_e6", "punc_e6",
                "wt_e7", "punc_e7", "wt_e8", "punc_e8", "wt_full", "punc_full"):
        require(is_strict_int(wa[fld]) and wa[fld] == 0,
                f"{key}: UNSAT receipt witness_audit.{fld} must be 0, got {wa[fld]!r}")


def verify_witness_only_receipt(key, doc, bg1, bg2, spec=None):
    require(isinstance(doc, dict), f"{key}: receipt must be JSON object")
    require(set(doc.keys()) == WITNESS_ONLY_KEYS,
            f"{key}: closed witness_only schema violation; unexpected={sorted(set(doc.keys()) - WITNESS_ONLY_KEYS)} missing={sorted(WITNESS_ONLY_KEYS - set(doc.keys()))}")
    require(doc["receipt_type"] == "witness_only", f"{key}: wrong receipt_type")
    for fld in ("bg", "ls", "Z", "layers", "witness_weight", "punc_weight"):
        require(is_strict_int(doc[fld]), f"{key}: non-int {fld}")
    bg, ls, Z, layers = doc["bg"], doc["ls"], doc["Z"], doc["layers"]
    mode = doc["mode"]
    require(mode in ("unpunc", "punc"), f"{key}: invalid mode {mode!r}")
    subcols = doc["subcols"]
    require(isinstance(subcols, list) and all(is_strict_int(x) for x in subcols) and len(set(subcols)) == len(subcols),
            f"{key}: invalid subcols")
    require(isinstance(doc["witness_source"], str) and len(doc["witness_source"].strip()) > 0,
            f"{key}: missing witness_source")

    if spec is not None:
        for fld in ("bg", "ls", "Z", "layers", "mode"):
            if fld in spec:
                require(doc[fld] == spec[fld], f"{key}: {fld}={doc[fld]} != expected {spec[fld]}")
        if "subcols" in spec:
            require(subcols == spec["subcols"], f"{key}: subcols mismatch")

    tbl = bg1 if bg == 1 else bg2
    aud = verify_witness(tbl, bg, ls, Z, doc["witness_core"], subcols or None, layers=layers)
    check_witness_audit_fields(key, doc["witness_audit"], aud)
    require(doc["witness_weight"] == aud["wt_at_layers"],
            f"{key}: serialized witness_weight={doc['witness_weight']} != verified {aud['wt_at_layers']}")
    require(doc["punc_weight"] == aud["punc_at_layers"],
            f"{key}: serialized punc_weight={doc['punc_weight']} != verified {aud['punc_at_layers']}")
    if spec is not None:
        if "expected_wt" in spec:
            require(aud["wt_at_layers"] == spec["expected_wt"], f"{key}: wt mismatch")
        if "expected_punc" in spec:
            require(aud["punc_at_layers"] == spec["expected_punc"], f"{key}: punc mismatch")
    return aud


def verify_composite_exact_receipt(key, doc, bg1, bg2, results_map, spec=None):
    require(isinstance(doc, dict), f"{key}: receipt must be JSON object")
    require(set(doc.keys()) == COMPOSITE_EXACT_KEYS,
            f"{key}: closed composite_exact schema violation; unexpected={sorted(set(doc.keys()) - COMPOSITE_EXACT_KEYS)} missing={sorted(COMPOSITE_EXACT_KEYS - set(doc.keys()))}")
    require(doc["receipt_type"] == "composite_exact", f"{key}: wrong receipt_type")
    for fld in ("bg", "ls", "Z", "layers", "proved_lb", "witness_weight", "punc_weight", "exact_d"):
        require(is_strict_int(doc[fld]), f"{key}: non-int {fld}")
    bg, ls, Z, layers = doc["bg"], doc["ls"], doc["Z"], doc["layers"]
    mode = doc["mode"]
    require(mode in ("unpunc", "punc"), f"{key}: invalid mode {mode!r}")
    subcols = doc["subcols"]
    require(isinstance(subcols, list) and all(is_strict_int(x) for x in subcols) and len(set(subcols)) == len(subcols),
            f"{key}: invalid subcols")
    require(isinstance(doc["witness_source"], str) and len(doc["witness_source"].strip()) > 0,
            f"{key}: missing witness_source")

    lb_file = doc["lower_bound_receipt"]
    require(isinstance(lb_file, str) and lb_file.endswith(".json"), f"{key}: invalid lower_bound_receipt")
    lb_key = os.path.splitext(lb_file)[0]
    require(lb_key in results_map, f"{key}: linked lower_bound_receipt {lb_file} missing")
    lb_doc = results_map[lb_key]
    require(lb_doc.get("receipt_type") == "prover_a_search", f"{key}: linked receipt is not prover_a_search")
    for fld in ("bg", "ls", "Z", "layers", "mode", "subcols"):
        require(lb_doc.get(fld) == doc[fld], f"{key}: linked receipt mismatch on {fld}")
    require(lb_doc.get("lower_bound_proved") is True and lb_doc.get("proved_lb") == doc["proved_lb"],
            f"{key}: linked receipt proved_lb={lb_doc.get('proved_lb')!r} != {doc['proved_lb']}")

    tbl = bg1 if bg == 1 else bg2
    aud = verify_witness(tbl, bg, ls, Z, doc["witness_core"], subcols or None, layers=layers)
    check_witness_audit_fields(key, doc["witness_audit"], aud)
    target_wt = aud["punc_at_layers"] if mode == "punc" else aud["wt_at_layers"]
    require(doc["witness_weight"] == target_wt, f"{key}: serialized witness_weight={doc['witness_weight']} != {target_wt}")
    require(doc["punc_weight"] == aud["punc_at_layers"], f"{key}: serialized punc_weight={doc['punc_weight']} != {aud['punc_at_layers']}")
    require(doc["exact_d"] == target_wt and doc["proved_lb"] == doc["exact_d"],
            f"{key}: composite exact_d={doc['exact_d']} inconsistent with proved_lb={doc['proved_lb']} and wt={target_wt}")
    if spec is not None:
        for fld in ("bg", "ls", "Z", "layers", "mode"):
            if fld in spec:
                require(doc[fld] == spec[fld], f"{key}: composite {fld}={doc[fld]!r} != expected {spec[fld]!r}")
        if "subcols" in spec:
            require(subcols == spec["subcols"], f"{key}: composite subcols={subcols!r} != expected {spec['subcols']!r}")
        if "expected_lower_bound_receipt" in spec:
            require(lb_file == spec["expected_lower_bound_receipt"],
                    f"{key}: composite lower_bound_receipt={lb_file!r} != expected {spec['expected_lower_bound_receipt']!r}")
        if "expected_exact_d" in spec:
            require(is_strict_int(doc["exact_d"]) and doc["exact_d"] == spec["expected_exact_d"],
                    f"{key}: exact_d mismatch")
    return aud


def verify_prover_a_receipt(key, doc, bg1, bg2, spec=None, verified_d_core_map=None):
    require(isinstance(doc, dict), f"{key}: receipt must be JSON object")
    require(set(doc.keys()) == PROVER_A_KEYS,
            f"{key}: closed prover_a_search schema violation; unexpected={sorted(set(doc.keys()) - PROVER_A_KEYS)} missing={sorted(PROVER_A_KEYS - set(doc.keys()))}")
    require(doc["receipt_type"] == "prover_a_search", f"{key}: wrong receipt_type")
    for fld in ("bg", "ls", "Z", "layers", "search_wmin", "search_wmax"):
        require(is_strict_int(doc[fld]), f"{key}: missing/non-int {fld}")
    bg, ls, Z, layers = doc["bg"], doc["ls"], doc["Z"], doc["layers"]
    mode = doc["mode"]
    require(mode in ("unpunc", "punc"), f"{key}: invalid mode {mode!r}")
    require(isinstance(doc["compiler"], str) and len(doc["compiler"].strip()) > 0, f"{key}: invalid compiler")
    subcols = doc["subcols"]
    require(isinstance(subcols, list) and all(is_strict_int(x) for x in subcols), f"{key}: invalid subcols")
    require(len(set(subcols)) == len(subcols), f"{key}: duplicate entries in subcols {subcols}")
    require(1 <= doc["search_wmin"] <= doc["search_wmax"],
            f"{key}: contradictory search range [{doc['search_wmin']}, {doc['search_wmax']}]")
    require(doc["search_wmax"] <= MAX_PROVER_A_W,
            f"{key}: unsupported search range [{doc['search_wmin']}, {doc['search_wmax']}] (supported 1..{MAX_PROVER_A_W})")

    if spec is not None:
        for fld in ("bg", "ls", "Z", "layers", "mode"):
            if fld in spec:
                require(doc[fld] == spec[fld], f"{key}: {fld}={doc[fld]} != expected {spec[fld]}")
        if "subcols" in spec:
            require(subcols == spec["subcols"], f"{key}: subcols={subcols} != expected {spec['subcols']}")

    verify_d_core_assumption(key, doc, verified_d_core_map or {})
    if spec is not None and "expected_d_core" in spec:
        require(doc["d_core_assumption"] == spec["expected_d_core"],
                f"{key}: d_core_assumption={doc['d_core_assumption']} != expected {spec['expected_d_core']}")

    require(type(doc["lower_bound_proved"]) is bool, f"{key}: non-bool lower_bound_proved")
    steps = doc["steps"]
    require(isinstance(steps, list) and len(steps) > 0, f"{key}: empty/missing steps")
    exp_branches = expected_branch_count(bg, mode, subcols)

    unsat_ws = []
    found_ws = []
    prev_w = doc["search_wmin"] - 1
    seen_found = False
    for st in steps:
        require(isinstance(st, dict) and set(st.keys()) == PROVER_A_STEP_KEYS,
                f"{key}: invalid step schema")
        w = st["w"]
        require(is_strict_int(w) and w == prev_w + 1 and w <= doc["search_wmax"],
                f"{key}: non-contiguous or out-of-range step w={w!r} (expected {prev_w + 1} <= {doc['search_wmax']})")
        require(not seen_found, f"{key}: unexpected search step w={w} after SAT step")
        prev_w = w
        require(type(st["found"]) is bool, f"{key}: non-bool step found")
        require(is_strict_int(st["nodes"]) and st["nodes"] > 0,
                f"{key}: step w={w} must have positive integer nodes, got {st['nodes']!r}")
        require(is_nonneg_finite_number(st["elapsed_sec"]),
                f"{key}: step w={w} elapsed_sec must be finite nonnegative number, got {st['elapsed_sec']!r}")
        require(is_strict_int(st["expected_branches"]) and st["expected_branches"] == exp_branches,
                f"{key}: step w={w} expected_branches mismatch")
        require(is_strict_int(st["completed_branches"]), f"{key}: step w={w} non-int completed_branches")
        npb = st["nodes_per_b0"]
        require(isinstance(npb, list) and len(npb) == exp_branches,
                f"{key}: step w={w} nodes_per_b0 length mismatch")
        require(all(is_strict_int(x) and x >= 0 for x in npb), f"{key}: non-int/negative nodes_per_b0")
        require(sum(npb) == st["nodes"], f"{key}: step w={w} sum(nodes_per_b0) != nodes")
        if not st["found"]:
            require(st["completed_branches"] == exp_branches,
                    f"{key}: incomplete UNSAT branches {st['completed_branches']} != {exp_branches}")
            require(all(x >= 1 for x in npb), f"{key}: UNSAT step w={w} has zero-node branch")
            unsat_ws.append(w)
        else:
            pos_branches = sum(1 for x in npb if x > 0)
            require(pos_branches >= 1, f"{key}: SAT step w={w} must visit at least 1 branch")
            first_zero = next((idx for idx, x in enumerate(npb) if x == 0), len(npb))
            require(all(x == 0 for x in npb[first_zero:]),
                    f"{key}: SAT step w={w} visited branches must form a contiguous prefix (gap detected in nodes_per_b0)")
            in_flight = pos_branches - st["completed_branches"]
            require(0 <= st["completed_branches"] < pos_branches and st["completed_branches"] < exp_branches,
                    f"{key}: invalid SAT completed_branches={st['completed_branches']} (visited_branches={pos_branches}, expected_branches={exp_branches})")
            require(1 <= in_flight <= 4,
                    f"{key}: SAT step w={w} impossible uncompleted visited branches={in_flight} (expected 1..4 workers)")
            found_ws.append(w)
            seen_found = True

    if not seen_found:
        require(prev_w == doc["search_wmax"],
                f"{key}: missing search history steps (ended at w={prev_w} < search_wmax={doc['search_wmax']})")

    proved_lb = doc["proved_lb"]
    if doc["lower_bound_proved"]:
        require(is_strict_int(proved_lb) and proved_lb >= 2, f"{key}: invalid proved_lb {proved_lb!r}")
        require(len(unsat_ws) > 0 and max(unsat_ws) == proved_lb - 1,
                f"{key}: proved_lb={proved_lb} does not match max UNSAT step (unsat={unsat_ws})")
    else:
        require(proved_lb is None and len(unsat_ws) == 0,
                f"{key}: lower_bound_proved=false inconsistent with proved_lb={proved_lb!r} or unsat={unsat_ws}")

    w_core = doc["witness_core"]
    exact_d = doc["exact_d"]
    wit_wt = doc["witness_weight"]
    tbl = bg1 if bg == 1 else bg2
    aud = None
    if seen_found:
        aud = verify_witness(tbl, bg, ls, Z, w_core, subcols or None, layers=layers)
        sat_step = steps[-1]
        if subcols:
            active_blocks = {b for b, _ in w_core}
            wit_b0_idx = next(i for i, col_id in enumerate(subcols) if col_id in active_blocks)
            min_active_block = subcols[wit_b0_idx]
            k_search_bits = len(w_core)
        elif mode == "punc":
            punc_blocks = [b for b, _ in w_core if b >= 2]
            require(len(punc_blocks) > 0, f"{key}: punctured SAT witness has no unpunctured block")
            min_active_block = min(punc_blocks)
            wit_b0_idx = min_active_block - 2
            k_search_bits = len(punc_blocks)
        else:
            min_active_block = min(b for b, _ in w_core)
            wit_b0_idx = min_active_block
            k_search_bits = len(w_core)
        require([min_active_block, 0] in w_core,
                f"{key}: SAT witness missing mandatory canonical position-0 anchor ({min_active_block}, 0)")
        win_nodes = sat_step["nodes_per_b0"][wit_b0_idx]
        require(win_nodes > 0,
                f"{key}: SAT witness canonical branch index {wit_b0_idx} was not visited (nodes_per_b0[{wit_b0_idx}]=0)")
        min_feasible_nodes = max(1, k_search_bits - (1 if k_search_bits == sat_step["w"] else 0))
        require(win_nodes >= min_feasible_nodes,
                f"{key}: SAT winning branch nodes={win_nodes} below minimum feasible depth {min_feasible_nodes} (k={k_search_bits}, W={sat_step['w']})")
        check_witness_audit_fields(key, doc["witness_audit"], aud)
        target_wt = aud["punc_at_layers"] if mode == "punc" else aud["wt_at_layers"]
        require(is_strict_int(wit_wt) and wit_wt == target_wt and wit_wt <= found_ws[0],
                f"{key}: serialized witness_weight={wit_wt!r} != verified {target_wt} (cutoff {found_ws[0]})")
        if proved_lb is not None:
            require(proved_lb <= target_wt, f"{key}: inconsistent proved_lb={proved_lb} > witness weight {target_wt}")
        if target_wt == 1 or (proved_lb is not None and proved_lb == target_wt):
            require(is_strict_int(exact_d) and exact_d == target_wt, f"{key}: exact_d={exact_d!r} must be strict int {target_wt}")
        else:
            require(exact_d is None, f"{key}: exact_d={exact_d!r} cannot be claimed without matching proved_lb")
    else:
        require(w_core == [] and wit_wt is None and exact_d is None,
                f"{key}: UNSAT prover_a_search receipt must have empty witness_core, witness_weight=null, exact_d=null")
        check_unsat_witness_audit_placeholder(key, doc["witness_audit"])

    if spec is not None:
        if "expected_exact_d" in spec:
            require(is_strict_int(exact_d) and is_strict_int(proved_lb)
                    and exact_d == spec["expected_exact_d"] and proved_lb == spec["expected_exact_d"],
                    f"{key}: exact_d/proved_lb mismatch vs expected {spec['expected_exact_d']}")
        if "expected_lb" in spec:
            require(is_strict_int(proved_lb) and proved_lb == spec["expected_lb"],
                    f"{key}: proved_lb={proved_lb!r} != exact expected_lb {spec['expected_lb']}")
    return aud


def verify_prover_b1_lrat_receipt(key, doc, b1_mod, data_dir, spec=None):
    require(isinstance(doc, dict), f"{key}: LRAT receipt must be dict")
    require(set(doc.keys()) == PROVER_B1_KEYS,
            f"{key}: closed prover_b1_lrat schema violation; unexpected={sorted(set(doc.keys()) - PROVER_B1_KEYS)} missing={sorted(PROVER_B1_KEYS - set(doc.keys()))}")
    require(doc["receipt_type"] == "prover_b1_lrat", f"{key}: wrong receipt_type")
    require(isinstance(doc["prover"], str) and doc["prover"] == "Prover_B1_SAT_CaDiCaL_LRAT",
            f"{key}: invalid B1 prover identifier {doc['prover']!r}")
    require(is_nonneg_finite_number(doc["elapsed_sec"]),
            f"{key}: B1 elapsed_sec must be finite nonnegative number, got {doc['elapsed_sec']!r}")
    require(doc["status"] == "UNSAT_ALL_LRAT_VERIFIED", f"{key}: LRAT status {doc['status']!r}")
    for fld in ("bg", "ls", "Z", "layers", "W", "proved_lb"):
        require(is_strict_int(doc[fld]), f"{key}: missing/non-int {fld}")
    bg, ls, Z, layers, W = doc["bg"], doc["ls"], doc["Z"], doc["layers"], doc["W"]
    subcols = doc["subcols"]
    require(isinstance(subcols, list) and all(is_strict_int(x) for x in subcols) and len(set(subcols)) == len(subcols),
            f"{key}: invalid subcols")
    require(doc["proved_lb"] == W + 1, f"{key}: proved_lb={doc['proved_lb']} != W+1")
    require(doc["witness_core"] is None and doc["witness_weight"] is None,
            f"{key}: UNSAT LRAT receipt must have null witness fields")

    csv_name = f"bg{bg}_ts38212_v1730.csv"
    require(doc["data_sha256"] == EXPECTED_DATA_SHA[csv_name], f"{key}: data_sha256 mismatch")

    if spec is not None:
        for fld in ("bg", "ls", "Z", "layers", "W"):
            require(doc[fld] == spec[fld], f"{key}: {fld}={doc[fld]} != expected {spec[fld]}")
        require(subcols == spec.get("subcols", []), f"{key}: subcols mismatch")

    # Independently recompute exact CNF nvars, nclauses, and cnf_sha256 for EVERY branch!
    csv_path = os.path.join(data_dir, csv_name)
    shifts, _, _, core_cols = b1_mod.load_bg(csv_path, bg, ls, Z)
    exp_b0s = subcols if subcols else list(range(core_cols))
    b0_results = doc["b0_results"]
    require(isinstance(b0_results, list) and len(b0_results) == len(exp_b0s),
            f"{key}: b0_results count mismatch")
    seen_b0 = set()
    for b0_idx, (r, exp_b0) in enumerate(zip(b0_results, exp_b0s)):
        require(isinstance(r, dict) and set(r.keys()) == PROVER_B1_BRANCH_KEYS,
                f"{key}: invalid b0_results entry schema")
        b0 = r["b0"]
        require(is_strict_int(b0) and b0 == exp_b0 and b0 not in seen_b0,
                f"{key}: duplicate or out-of-order b0={b0!r} (expected {exp_b0})")
        seen_b0.add(b0)
        require(r["status"] == "UNSAT_LRAT_VERIFIED", f"{key}: b0={b0} status={r['status']!r}")
        exp_nvars, exp_clauses, _, _ = b1_mod.build_cnf_for_b0(shifts, Z, layers, exp_b0s, b0_idx, W)
        exp_cnf_sha = hashlib.sha256(b1_mod.serialize_dimacs_bytes(exp_nvars, exp_clauses)).hexdigest()
        require(is_strict_int(r["nvars"]) and r["nvars"] == exp_nvars,
                f"{key}: b0={b0} nvars={r['nvars']!r} != exact recomputed {exp_nvars}")
        require(is_strict_int(r["nclauses"]) and r["nclauses"] == len(exp_clauses),
                f"{key}: b0={b0} nclauses={r['nclauses']!r} != exact recomputed {len(exp_clauses)}")
        require(r["cnf_sha256"] == exp_cnf_sha,
                f"{key}: b0={b0} cnf_sha256 mismatch")
        require(is_strict_int(r["lrat_bytes"]) and r["lrat_bytes"] >= 10,
                f"{key}: b0={b0} invalid lrat_bytes={r['lrat_bytes']!r}")
        require(is_hex64(r["lrat_sha256"]), f"{key}: b0={b0} invalid lrat_sha256")
        require(is_nonneg_finite_number(r["elapsed_sec"]),
                f"{key}: b0={b0} elapsed_sec must be finite nonnegative number, got {r['elapsed_sec']!r}")
    return len(b0_results)


def verify_prover_b2_receipt(key, doc, spec=None, verified_d_core_map=None):
    require(isinstance(doc, dict), f"{key}: B2 receipt must be dict")
    require(set(doc.keys()) == PROVER_B2_KEYS,
            f"{key}: closed prover_b2_search schema violation; unexpected={sorted(set(doc.keys()) - PROVER_B2_KEYS)} missing={sorted(PROVER_B2_KEYS - set(doc.keys()))}")
    require(doc["receipt_type"] == "prover_b2_search", f"{key}: wrong receipt_type")
    require(isinstance(doc["prover"], str) and doc["prover"] == "Prover_B2_C11_Bitset",
            f"{key}: invalid B2 prover identifier {doc['prover']!r}")
    require(isinstance(doc["compiler"], str) and len(doc["compiler"].strip()) > 0,
            f"{key}: invalid B2 compiler identifier {doc['compiler']!r}")
    require(is_nonneg_finite_number(doc["elapsed_sec"]),
            f"{key}: B2 elapsed_sec must be finite nonnegative number, got {doc['elapsed_sec']!r}")
    for fld in ("bg", "ls", "Z", "layers", "W", "proved_lb", "total_nodes", "expected_branches", "completed_branches"):
        require(is_strict_int(doc[fld]), f"{key}: missing/non-int {fld}")
    subcols = doc["subcols"]
    require(isinstance(subcols, list) and all(is_strict_int(x) for x in subcols) and len(set(subcols)) == len(subcols),
            f"{key}: B2 invalid subcols")
    require(doc["mode"] == "unpunc", f"{key}: B2 mode must be 'unpunc'")
    verify_d_core_assumption(key, doc, verified_d_core_map or {})
    require(doc["found"] is False and doc["lower_bound_proved"] is True,
            f"{key}: B2 UNSAT receipt must have found=false and lower_bound_proved=true")
    require(doc["witness_core"] == [] and doc["witness_weight"] is None,
            f"{key}: B2 UNSAT receipt must have empty witness_core and witness_weight=null")
    require(doc["proved_lb"] == doc["W"] + 1, f"{key}: B2 proved_lb != W+1")
    require(doc["total_nodes"] > 0, f"{key}: B2 total_nodes must be > 0")
    exp_b = expected_branch_count(doc["bg"], "unpunc", subcols)
    require(doc["expected_branches"] == exp_b and doc["completed_branches"] == exp_b,
            f"{key}: B2 incomplete branches")
    npb = doc["nodes_per_b0"]
    require(isinstance(npb, list) and len(npb) == exp_b and all(is_strict_int(x) and x >= 1 for x in npb),
            f"{key}: B2 invalid nodes_per_b0 (every UNSAT branch must visit >= 1 node)")
    require(sum(npb) == doc["total_nodes"], f"{key}: B2 sum(nodes_per_b0) != total_nodes")

    if spec is not None:
        for fld in ("bg", "ls", "Z", "layers", "W"):
            require(doc[fld] == spec[fld], f"{key}: B2 {fld} mismatch")
        require(subcols == spec.get("subcols", []), f"{key}: B2 subcols mismatch")
        if "expected_d_core" in spec:
            require(doc["d_core_assumption"] == spec["expected_d_core"],
                    f"{key}: B2 d_core_assumption mismatch")


def build_expected_inventory():
    inv_a = {
        "bg1_ls1_Z3_E4": {"bg": 1, "ls": 1, "Z": 3, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 2, "expected_d_core": 0},
        "bg1_ls1_Z3_puncE4": {"bg": 1, "ls": 1, "Z": 3, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": 2, "expected_d_core": 0},
        "bg1_ls1_Z6_E4": {"bg": 1, "ls": 1, "Z": 6, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 2, "expected_d_core": 0},
        "bg1_ls1_Z6_puncE4": {"bg": 1, "ls": 1, "Z": 6, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": 2, "expected_d_core": 0},
        "bg1_ls1_Z12_E4": {"bg": 1, "ls": 1, "Z": 12, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 4, "expected_d_core": 0},
        "bg1_ls1_Z12_puncE4": {"bg": 1, "ls": 1, "Z": 12, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": 3, "expected_d_core": 0},
        "bg1_ls1_Z24_E4": {"bg": 1, "ls": 1, "Z": 24, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 5, "expected_d_core": 0},
        "bg1_ls1_Z24_puncE4": {"bg": 1, "ls": 1, "Z": 24, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": 5, "expected_d_core": 0},
        "bg1_ls1_Z48_E4": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 6, "expected_d_core": 0},
        "bg1_ls1_Z48_puncE4": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": 5, "expected_d_core": 0},
        "bg1_ls1_Z96_E4": {"bg": 1, "ls": 1, "Z": 96, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 6, "expected_d_core": 0},
        "bg1_ls1_Z96_puncE4": {"bg": 1, "ls": 1, "Z": 96, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": 6, "expected_d_core": 0},
        "bg1_ls1_Z192_E4": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 10, "expected_d_core": 0},
        "bg1_ls1_Z192_puncE4_w8": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "mode": "punc", "subcols": [], "expected_lb": 9, "expected_d_core": 0},
        "bg1_ls1_Z384_E4": {"bg": 1, "ls": 1, "Z": 384, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 11, "expected_d_core": 0},
        "bg1_ls1_Z384_E5_w11": {"bg": 1, "ls": 1, "Z": 384, "layers": 5, "mode": "unpunc", "subcols": [], "expected_exact_d": 11, "expected_d_core": 0},
        "bg1_ls1_Z384_E6_w11": {"bg": 1, "ls": 1, "Z": 384, "layers": 6, "mode": "unpunc", "subcols": [], "expected_lb": 12, "expected_d_core": 11},
        "bg1_ls1_Z24_S7": {"bg": 1, "ls": 1, "Z": 24, "layers": 4, "mode": "unpunc", "subcols": S7_COLS, "expected_exact_d": 8, "expected_d_core": 0},
        "bg1_ls1_Z48_S7": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "mode": "unpunc", "subcols": S7_COLS, "expected_exact_d": 8, "expected_d_core": 0},
        "bg1_ls1_Z96_S7": {"bg": 1, "ls": 1, "Z": 96, "layers": 4, "mode": "unpunc", "subcols": S7_COLS, "expected_exact_d": 14, "expected_d_core": 0},
        "bg1_ls1_Z192_S7": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "mode": "unpunc", "subcols": S7_COLS, "expected_exact_d": 14, "expected_d_core": 0},
        "bg1_ls1_Z384_S7": {"bg": 1, "ls": 1, "Z": 384, "layers": 4, "mode": "unpunc", "subcols": S7_COLS, "expected_exact_d": 14, "expected_d_core": 0},
        "bg1_ls0_Z256_E4": {"bg": 1, "ls": 0, "Z": 256, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 11, "expected_d_core": 0},
        "bg1_ls2_Z320_E4": {"bg": 1, "ls": 2, "Z": 320, "layers": 4, "mode": "unpunc", "subcols": [], "expected_lb": 12, "expected_d_core": 0},
        "bg1_ls3_Z224_E4": {"bg": 1, "ls": 3, "Z": 224, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 9, "expected_d_core": 0},
        "bg1_ls4_Z288_E4": {"bg": 1, "ls": 4, "Z": 288, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 11, "expected_d_core": 0},
        "bg1_ls5_Z352_E4": {"bg": 1, "ls": 5, "Z": 352, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 11, "expected_d_core": 0},
        "bg1_ls6_Z208_E4": {"bg": 1, "ls": 6, "Z": 208, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 10, "expected_d_core": 0},
        "bg1_ls7_Z240_E4": {"bg": 1, "ls": 7, "Z": 240, "layers": 4, "mode": "unpunc", "subcols": [], "expected_lb": 12, "expected_d_core": 0},
        "proverA_llvm23_bg1_ls1_Z384_W10": {"bg": 1, "ls": 1, "Z": 384, "layers": 4, "mode": "unpunc", "subcols": [], "expected_lb": 11, "expected_d_core": 0},
        "proverA_llvm23_bg1_ls1_Z192_W9": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "mode": "unpunc", "subcols": [], "expected_lb": 10, "expected_d_core": 0},
        "proverA_llvm23_bg1_S7_Z192_W13": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "mode": "unpunc", "subcols": S7_COLS, "expected_lb": 14, "expected_d_core": 0},
        "proverA_llvm23_bg2_ls1_Z384_E6_W11": {"bg": 2, "ls": 1, "Z": 384, "layers": 6, "mode": "unpunc", "subcols": [], "expected_lb": 12, "expected_d_core": 0},
    }
    for ls, Z in Z_MAX.items():
        inv_a[f"bg1_ls{ls}_Z{Z}_puncE4_w7"] = {"bg": 1, "ls": ls, "Z": Z, "layers": 4, "mode": "punc", "subcols": [], "expected_lb": 8, "expected_d_core": 0}
        inv_a[f"bg2_ls{ls}_Z{Z}_E4"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 4, "mode": "unpunc", "subcols": [], "expected_exact_d": 8, "expected_d_core": 0}
        inv_a[f"bg2_ls{ls}_Z{Z}_E5"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 5, "mode": "unpunc", "subcols": [], "expected_exact_d": 8, "expected_d_core": 0}
        inv_a[f"bg2_ls{ls}_Z{Z}_E6"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 6, "mode": "unpunc", "subcols": [], "expected_exact_d": 12, "expected_d_core": 0}
        inv_a[f"bg2_ls{ls}_Z{Z}_E7"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 7, "mode": "unpunc", "subcols": [], "expected_exact_d": 14, "expected_d_core": 8}
        inv_a[f"bg2_ls{ls}_Z{Z}_E8"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 8, "mode": "unpunc", "subcols": [], "expected_lb": 15, "expected_d_core": 8}
        exp_p = 7 if ls in (0, 1, 3) else 8
        inv_a[f"bg2_ls{ls}_Z{Z}_puncE4"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 4, "mode": "punc", "subcols": [], "expected_exact_d": exp_p, "expected_d_core": 0}

    inv_comp = {
        "bg1_ls1_Z192_puncE4_exact9": {
            "bg": 1, "ls": 1, "Z": 192, "layers": 4, "mode": "punc", "subcols": [],
            "expected_lower_bound_receipt": "bg1_ls1_Z192_puncE4_w8.json", "expected_exact_d": 9,
        },
    }

    inv_wit = {
        "bg1_ls1_Z384_E4_punc10_witness": {"bg": 1, "ls": 1, "Z": 384, "layers": 4, "mode": "punc", "subcols": [], "expected_wt": 11, "expected_punc": 10},
        "bg1_ls2_Z320_E6_gsi_witness": {"bg": 1, "ls": 2, "Z": 320, "layers": 6, "mode": "unpunc", "subcols": [], "expected_wt": 12, "expected_punc": 12},
        "bg1_ls6_Z208_E6_gsi_witness": {"bg": 1, "ls": 6, "Z": 208, "layers": 6, "mode": "unpunc", "subcols": [], "expected_wt": 10, "expected_punc": 10},
        "bg1_ls7_Z240_E6_gsi_witness": {"bg": 1, "ls": 7, "Z": 240, "layers": 6, "mode": "unpunc", "subcols": [], "expected_wt": 12, "expected_punc": 12},
    }

    inv_b1 = {
        "proverB1_lrat_bg1_S7_Z48_W7": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "W": 7, "subcols": S7_COLS},
        "proverB1_lrat_bg1_S7_Z192_W8": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "W": 8, "subcols": S7_COLS},
        "proverB1_lrat_bg1_ls1_Z48_W5": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "W": 5, "subcols": []},
        "proverB1_lrat_bg1_ls1_Z96_W5": {"bg": 1, "ls": 1, "Z": 96, "layers": 4, "W": 5, "subcols": []},
    }
    for ls, Z in Z_MAX.items():
        inv_b1[f"proverB1_lrat_bg2_ls{ls}_Z{Z}_W7"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 4, "W": 7, "subcols": []}

    inv_b2 = {
        "proverB2_c99_bg1_ls1_Z48_W5": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "W": 5, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls1_Z96_W5": {"bg": 1, "ls": 1, "Z": 96, "layers": 4, "W": 5, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_S7_Z24_W7": {"bg": 1, "ls": 1, "Z": 24, "layers": 4, "W": 7, "subcols": S7_COLS, "expected_d_core": 0},
        "proverB2_c99_bg1_S7_Z48_W7": {"bg": 1, "ls": 1, "Z": 48, "layers": 4, "W": 7, "subcols": S7_COLS, "expected_d_core": 0},
        "proverB2_c99_bg1_S7_Z96_W13": {"bg": 1, "ls": 1, "Z": 96, "layers": 4, "W": 13, "subcols": S7_COLS, "expected_d_core": 0},
        "proverB2_c99_bg1_S7_Z192_W13": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "W": 13, "subcols": S7_COLS, "expected_d_core": 0},
        "proverB2_c99_bg1_S7_Z384_W13": {"bg": 1, "ls": 1, "Z": 384, "layers": 4, "W": 13, "subcols": S7_COLS, "expected_d_core": 0},
        "proverB2_c99_bg1_ls0_Z256_W10": {"bg": 1, "ls": 0, "Z": 256, "layers": 4, "W": 10, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls1_Z192_W9": {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "W": 9, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls1_Z384_W10": {"bg": 1, "ls": 1, "Z": 384, "layers": 4, "W": 10, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls1_Z384_E6_W11": {"bg": 1, "ls": 1, "Z": 384, "layers": 6, "W": 11, "subcols": [], "expected_d_core": 11},
        "proverB2_c99_bg1_ls2_Z320_W11": {"bg": 1, "ls": 2, "Z": 320, "layers": 4, "W": 11, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls3_Z224_W8": {"bg": 1, "ls": 3, "Z": 224, "layers": 4, "W": 8, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls4_Z288_W10": {"bg": 1, "ls": 4, "Z": 288, "layers": 4, "W": 10, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls5_Z352_W10": {"bg": 1, "ls": 5, "Z": 352, "layers": 4, "W": 10, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls6_Z208_W9": {"bg": 1, "ls": 6, "Z": 208, "layers": 4, "W": 9, "subcols": [], "expected_d_core": 0},
        "proverB2_c99_bg1_ls7_Z240_W11": {"bg": 1, "ls": 7, "Z": 240, "layers": 4, "W": 11, "subcols": [], "expected_d_core": 0},
    }
    for ls, Z in Z_MAX.items():
        inv_b2[f"proverB2_c99_bg2_ls{ls}_Z{Z}_E4_W7"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 4, "W": 7, "subcols": [], "expected_d_core": 0}
        inv_b2[f"proverB2_c99_bg2_ls{ls}_Z{Z}_E6_W11"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 6, "W": 11, "subcols": [], "expected_d_core": 8}
        inv_b2[f"proverB2_c99_bg2_ls{ls}_Z{Z}_E7_W13"] = {"bg": 2, "ls": ls, "Z": Z, "layers": 7, "W": 13, "subcols": [], "expected_d_core": 8}
    return inv_a, inv_comp, inv_wit, inv_b1, inv_b2


def select_max_weight_unsat_step(doc):
    """Shared replay selection rule: pick the UNSAT step with the largest weight cutoff."""
    unsat_steps = [st for st in doc["steps"] if not st["found"]]
    if not unsat_steps:
        return None
    return max(unsat_steps, key=lambda st: st["w"])


def verify_results_bundle(res_dir, data_dir, bg1, bg2, b1_mod):
    inv_a, inv_comp, inv_wit, inv_b1, inv_b2 = build_expected_inventory()
    expected_keys = set(inv_a) | set(inv_comp) | set(inv_wit) | set(inv_b1) | set(inv_b2)
    results_map = {}
    stored_audit_docs = []
    for fp in sorted(glob.glob(os.path.join(res_dir, "*.json"))):
        key = os.path.splitext(os.path.basename(fp))[0]
        doc = load_json_strict(fp)
        if key.startswith("audit_"):
            require(isinstance(doc, dict) and doc.get("status") == "ALL_CHECKS_PASSED",
                    f"Stored audit receipt {key}.json has non-passing status: {doc.get('status')!r}")
            stored_audit_docs.append((key, doc))
            continue
        require(key in expected_keys, f"Unexpected unlisted result JSON: {key}.json")
        results_map[key] = doc

    verified_d_core_map = {}
    verified_e8_ub = {}
    witnesses_verified = 0

    e4_keys = [k for k, sp in sorted(inv_a.items()) if sp["layers"] == 4 and sp["mode"] == "unpunc" and not sp["subcols"]]
    other_keys = [k for k in sorted(inv_a.keys()) if k not in set(e4_keys)]

    for key in e4_keys:
        require(key in results_map, f"Missing required Prover A receipt: {key}.json")
        doc = results_map[key]
        aud = verify_prover_a_receipt(key, doc, bg1, bg2, inv_a[key], verified_d_core_map)
        if aud is not None:
            witnesses_verified += 1
        if key == "bg1_ls1_Z384_E4":
            require(aud is not None and aud["wt_e7_to_e23"] == EXPECTED_Z384_E7_TO_E23_UB,
                    f"BG1 Z=384 E[7..23] extended witness UB mismatch: got {aud['wt_e7_to_e23'] if aud else None} != {EXPECTED_Z384_E7_TO_E23_UB}")
        if doc["proved_lb"] is not None:
            ck = (doc["bg"], doc["ls"], doc["Z"])
            verified_d_core_map[ck] = max(verified_d_core_map.get(ck, 0), doc["proved_lb"])

    for key in other_keys:
        require(key in results_map, f"Missing required Prover A receipt: {key}.json")
        doc = results_map[key]
        aud = verify_prover_a_receipt(key, doc, bg1, bg2, inv_a[key], verified_d_core_map)
        if aud is not None:
            witnesses_verified += 1
            if doc["bg"] == 2 and doc["layers"] == 7:
                verified_e8_ub[(2, doc["ls"], doc["Z"])] = aud["wt_e8"]

    for key, spec in sorted(inv_comp.items()):
        require(key in results_map, f"Missing required composite receipt: {key}.json")
        verify_composite_exact_receipt(key, results_map[key], bg1, bg2, results_map, spec)
        witnesses_verified += 1

    for key, spec in sorted(inv_wit.items()):
        require(key in results_map, f"Missing required witness_only receipt: {key}.json")
        verify_witness_only_receipt(key, results_map[key], bg1, bg2, spec)
        witnesses_verified += 1

    for ls, Z in Z_MAX.items():
        k8 = f"bg2_ls{ls}_Z{Z}_E8"
        ub8 = verified_e8_ub[(2, ls, Z)]
        lb8 = results_map[k8]["proved_lb"]
        require(lb8 <= ub8, f"{k8}: proved_lb={lb8} exceeds verified E[8] witness UB {ub8}")

    # Dual-compiler bit-exact node & branch-vector check WITH distinct compiler-identity enforcement!
    for llvm_key, apple_key, w_chk in DUAL_COMPILER_PAIRS:
        d_llvm = results_map[llvm_key]
        d_apple = results_map[apple_key]
        c_llvm = d_llvm["compiler"]
        c_apple = d_apple["compiler"]
        require(c_llvm != c_apple, f"Dual-compiler receipts share identical compiler {c_llvm!r}")
        require("apple" in c_apple.lower(), f"{apple_key}: expected Apple Clang compiler, got {c_apple!r}")
        require("apple" not in c_llvm.lower() and "clang-23" in c_llvm.lower(),
                f"{llvm_key}: expected upstream LLVM Clang 23 compiler, got {c_llvm!r}")
        s_llvm = [s for s in d_llvm["steps"] if s["w"] == w_chk]
        s_apple = [s for s in d_apple["steps"] if s["w"] == w_chk]
        require(len(s_llvm) == 1 and len(s_apple) == 1, f"Missing dual-compiler step w={w_chk}")
        require(s_llvm[0]["found"] is False and s_apple[0]["found"] is False, f"Dual-compiler SAT mismatch")
        require(s_llvm[0]["nodes"] == s_apple[0]["nodes"],
                f"Dual-compiler node mismatch {llvm_key}: {s_llvm[0]['nodes']} != {s_apple[0]['nodes']}")
        require(s_llvm[0]["nodes_per_b0"] == s_apple[0]["nodes_per_b0"],
                f"Dual-compiler branch vector mismatch on {llvm_key}")

    total_lrat_proofs = 0
    for key, spec in sorted(inv_b1.items()):
        require(key in results_map, f"Missing required Prover B1 LRAT receipt: {key}.json")
        total_lrat_proofs += verify_prover_b1_lrat_receipt(key, results_map[key], b1_mod, data_dir, spec)

    for key, spec in sorted(inv_b2.items()):
        require(key in results_map, f"Missing required Prover B2 receipt: {key}.json")
        verify_prover_b2_receipt(key, results_map[key], spec, verified_d_core_map)

    # Compute exact eligible replay inventory and realizable (suites, branches) pairs from actual results
    primary_unsat_a_nodes = []
    for key, doc in sorted(results_map.items()):
        if doc.get("receipt_type") == "prover_a_search" and not key.startswith("proverA_llvm23_"):
            max_st = select_max_weight_unsat_step(doc)
            if max_st is not None:
                primary_unsat_a_nodes.append(max_st["nodes"])
    b2_nodes = [doc["total_nodes"] for doc in results_map.values() if doc.get("receipt_type") == "prover_b2_search"]
    b1_z_branches = [(doc["Z"], len(doc["b0_results"])) for doc in results_map.values() if doc.get("receipt_type") == "prover_b1_lrat"]
    # DP over all subsets of B1 suites to verify realizable (suites, branches) pairs
    realizable_lrat_pairs = {(0, 0)}
    for _, n_br in b1_z_branches:
        realizable_lrat_pairs |= {(sc + 1, bc + n_br) for sc, bc in realizable_lrat_pairs}

    def req_strict_int_eq(obj, fld, expected, ctx):
        val = obj.get(fld)
        require(is_strict_int(val) and val == expected,
                f"Stored audit receipt {ctx} {fld}={val!r} must be strict int {expected}")

    for akey, adoc in stored_audit_docs:
        require(set(adoc.keys()) == AUDIT_RECEIPT_KEYS,
                f"Stored audit receipt {akey}.json closed schema violation; unexpected={sorted(set(adoc.keys()) - AUDIT_RECEIPT_KEYS)} missing={sorted(AUDIT_RECEIPT_KEYS - set(adoc.keys()))}")
        req_strict_int_eq(adoc, "prover_a_search_receipts", len(inv_a), f"{akey}.json")
        req_strict_int_eq(adoc, "composite_exact_receipts", len(inv_comp), f"{akey}.json")
        req_strict_int_eq(adoc, "witness_only_receipts", len(inv_wit), f"{akey}.json")
        req_strict_int_eq(adoc, "witnesses_verified", witnesses_verified, f"{akey}.json")
        req_strict_int_eq(adoc, "dual_compiler_matches", len(DUAL_COMPILER_PAIRS), f"{akey}.json")
        req_strict_int_eq(adoc, "lrat_suites_metadata_checked", len(inv_b1), f"{akey}.json")
        req_strict_int_eq(adoc, "lrat_branches_cnf_recomputed", total_lrat_proofs, f"{akey}.json")
        req_strict_int_eq(adoc, "b2_metadata_checked", len(inv_b2), f"{akey}.json")
        req_strict_int_eq(adoc, "lean_declared_theorems", len(EXPECTED_CORE_THEOREMS) + len(EXPECTED_WITNESS_THEOREMS), f"{akey}.json")
        req_strict_int_eq(adoc, "lean_distinct_witness_pairs", 58, f"{akey}.json")

        tv = adoc["tables_verified"]
        exp_tv = {"bg1_nnz": len(bg1), "bg2_nnz": len(bg2), "lifting_sizes": 51, "puncturing_injective_lifts": 102}
        require(isinstance(tv, dict) and set(tv.keys()) == set(exp_tv.keys()),
                f"Stored audit receipt {akey}.json tables_verified schema mismatch")
        for tfld, tval in exp_tv.items():
            req_strict_int_eq(tv, tfld, tval, f"{akey}.json tables_verified")

        mw_doc = adoc["macwilliams_z3"]
        exp_mw = {
            "C_E4_3": [0, 9, 24, 738, 5673, 74909],
            "C_E6_3": [0, 9, 6, 297, 1317, 21895],
            "Cp_E4_3": [0, 45, 968, 15852, 218232, 2442557],
        }
        require(isinstance(mw_doc, dict) and set(mw_doc.keys()) == set(exp_mw.keys()),
                f"Stored audit receipt {akey}.json macwilliams_z3 schema mismatch")
        for mk, mv in exp_mw.items():
            got = mw_doc[mk]
            require(isinstance(got, list) and len(got) == len(mv)
                    and all(is_strict_int(x) and x == y for x, y in zip(got, mv, strict=True)),
                    f"Stored audit receipt {akey}.json macwilliams_z3.{mk} strict-int mismatch: {got!r}")

        rcfg = adoc["replay_config"]
        require(isinstance(rcfg, dict) and set(rcfg.keys()) == REPLAY_CONFIG_KEYS,
                f"Stored audit receipt {akey}.json replay_config schema violation")
        for bfld in ("replay_native", "replay_lrat", "lrat_check_enabled", "cadical_enabled"):
            require(type(rcfg[bfld]) is bool, f"Stored audit receipt {akey}.json replay_config.{bfld} must be bool")
        for ifld in ("replay_max_nodes", "replay_lrat_max_Z"):
            require(is_strict_int(rcfg[ifld]) and rcfg[ifld] >= 0,
                    f"Stored audit receipt {akey}.json replay_config.{ifld} must be nonnegative strict int")
        if rcfg["replay_lrat"]:
            require(rcfg["lrat_check_enabled"] is True and rcfg["cadical_enabled"] is True,
                    f"Stored audit receipt {akey}.json claims replay_lrat=true without both lrat_check_enabled and cadical_enabled")

        expected_tamper_total = TAMPER_BASE_COUNT + (TAMPER_LRAT_DELTA if rcfg["lrat_check_enabled"] else 0) + (
            TAMPER_CADICAL_DELTA if (rcfg["lrat_check_enabled"] and rcfg["cadical_enabled"]) else 0
        )
        supported_totals = {TAMPER_BASE_COUNT, TAMPER_BASE_COUNT + TAMPER_LRAT_DELTA,
                            TAMPER_BASE_COUNT + TAMPER_LRAT_DELTA + TAMPER_CADICAL_DELTA}
        t_rej, t_tot = adoc["tamper_controls_rejected"], adoc["tamper_controls_total"]
        require(is_strict_int(t_rej) and is_strict_int(t_tot)
                and t_tot in supported_totals and t_tot == expected_tamper_total and t_rej == t_tot,
                f"Stored audit receipt {akey}.json invalid tamper control counts: {t_rej!r}/{t_tot!r} (expected {expected_tamper_total})")

        ra, rb2 = adoc["live_native_replayed_a"], adoc["live_native_replayed_b2"]
        rs, rbr = adoc["live_lrat_replayed_suites"], adoc["live_lrat_replayed_branches"]
        for r_fld, r_val in (("live_native_replayed_a", ra), ("live_native_replayed_b2", rb2),
                             ("live_lrat_replayed_suites", rs), ("live_lrat_replayed_branches", rbr)):
            require(is_strict_int(r_val) and r_val >= 0, f"Stored audit receipt {akey}.json invalid {r_fld}")
        require(ra <= len(primary_unsat_a_nodes),
                f"Stored audit receipt {akey}.json live_native_replayed_a={ra} exceeds eligible {len(primary_unsat_a_nodes)}")
        require(rb2 <= len(b2_nodes),
                f"Stored audit receipt {akey}.json live_native_replayed_b2={rb2} exceeds eligible {len(b2_nodes)}")
        require((rs, rbr) in realizable_lrat_pairs,
                f"Stored audit receipt {akey}.json impossible live LRAT (suites={rs}, branches={rbr}) combination")
        if not rcfg["replay_native"]:
            require(ra == 0 and rb2 == 0,
                    f"Stored audit receipt {akey}.json reports native replay ({ra},{rb2}) with replay_native=false")
        else:
            mn = rcfg["replay_max_nodes"]
            exp_ra = sum(1 for n in primary_unsat_a_nodes if mn == 0 or n <= mn)
            exp_rb2 = sum(1 for n in b2_nodes if mn == 0 or n <= mn)
            require(ra == exp_ra and rb2 == exp_rb2,
                    f"Stored audit receipt {akey}.json native replay counts ({ra},{rb2}) != eligible ({exp_ra},{exp_rb2}) for max_nodes={mn}")
        if not rcfg["replay_lrat"]:
            require(rs == 0 and rbr == 0,
                    f"Stored audit receipt {akey}.json reports LRAT replay ({rs},{rbr}) with replay_lrat=false")
        else:
            mz = rcfg["replay_lrat_max_Z"]
            exp_rs = sum(1 for z, _ in b1_z_branches if mz == 0 or z <= mz)
            exp_rbr = sum(nb for z, nb in b1_z_branches if mz == 0 or z <= mz)
            require(rs == exp_rs and rbr == exp_rbr,
                    f"Stored audit receipt {akey}.json LRAT replay counts ({rs},{rbr}) != eligible ({exp_rs},{exp_rbr}) for max_Z={mz}")
        require(type(adoc["python_debug_flag"]) is bool,
                f"Stored audit receipt {akey}.json non-bool python_debug_flag")

    return {
        "results_map": results_map,
        "verified_d_core_map": verified_d_core_map,
        "prover_a_search_count": len(inv_a),
        "composite_exact_count": len(inv_comp),
        "witness_only_count": len(inv_wit),
        "witnesses_verified": witnesses_verified,
        "dual_compiler_matches": len(DUAL_COMPILER_PAIRS),
        "lrat_suites": len(inv_b1),
        "lrat_proofs": total_lrat_proofs,
        "b2_proofs": len(inv_b2),
    }


def strip_lean_comments(raw):
    """Single-pass Lean 4 lexical comment stripper (strings, line comments, nested block comments)."""
    out = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c2 = raw[i]
                out.append(c2)
                if c2 == '\\' and i + 1 < n:
                    i += 1
                    out.append(raw[i])
                    i += 1
                    continue
                i += 1
                if c2 == '"':
                    break
            continue
        if ch == '-' and i + 1 < n and raw[i + 1] == '-':
            i += 2
            while i < n and raw[i] != '\n':
                i += 1
            continue
        if ch == '/' and i + 1 < n and raw[i + 1] == '-':
            depth = 1
            i += 2
            while i < n and depth > 0:
                if raw[i] == '/' and i + 1 < n and raw[i + 1] == '-':
                    depth += 1
                    i += 2
                elif raw[i] == '-' and i + 1 < n and raw[i + 1] == '/':
                    depth -= 1
                    i += 2
                else:
                    if raw[i] == '\n':
                        out.append('\n')
                    i += 1
            require(depth == 0, "Unclosed block comment in Lean source")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def verify_lean_tree(lean_dir, bg1=None, bg2=None, root_dir=None):
    require(os.path.isdir(lean_dir), f"Missing required Lean directory: {lean_dir}")
    for rel in REQUIRED_LEAN_FILES:
        fp = os.path.join(lean_dir, rel)
        require(os.path.isfile(fp), f"Missing required Lean artifact: {rel}")

    tc = open(os.path.join(lean_dir, "lean-toolchain")).read().strip()
    require(tc == EXPECTED_TOOLCHAIN, f"Unexpected lean-toolchain {tc!r} != {EXPECTED_TOOLCHAIN!r}")

    lm = load_json_strict(os.path.join(lean_dir, "lake-manifest.json"))
    require(lm.get("name") == "nr_ldpc_exact_dmin", f"Invalid lake-manifest package name: {lm.get('name')!r}")

    forbidden = re.compile(r"\b(sorry|admit|native_decide|axiom|Float|unsafe)\b")
    declared_core_list = []
    verified_core_sigs = set()
    declared_witnesses_list = []
    seen_lean_modules = set()
    structural_raw_hashes = {}
    for dirpath, _, filenames in os.walk(lean_dir):
        if ".lake" in dirpath.split(os.sep):
            continue
        for fn in filenames:
            if not fn.endswith(".lean"):
                continue
            fp = os.path.join(dirpath, fn)
            rel = os.path.relpath(fp, lean_dir).replace(os.sep, "/")
            cleaned = strip_lean_comments(open(fp).read())
            m = forbidden.search(cleaned)
            if m is not None:
                raise AuditError(f"Forbidden Lean token {m.group(0)!r} in {rel}")
            require(rel in EXPECTED_LEAN_MODULES, f"Unexpected extra Lean module in lean/: {rel}")
            seen_lean_modules.add(rel)
            if rel in EXPECTED_STRUCTURAL_SHA256:
                structural_raw_hashes[rel] = hashlib.sha256(open(fp, "rb").read()).hexdigest()
            require("«" not in cleaned and "»" not in cleaned,
                    f"Guillemet-quoted identifier forbidden in {rel}")
            if rel in ("LDPC5G/Core.lean", "LDPC5G/Theorems.lean"):
                all_tl = re.findall(r"\b(theorem|lemma)\s+([^\s:({\[]+)", cleaned)
                exp_tl = EXPECTED_CORE_ALL_THEOREM_LEMMAS if rel == "LDPC5G/Core.lean" else EXPECTED_THEOREMS_ALL_THEOREM_LEMMAS
                for kind, d in all_tl:
                    if kind == "theorem":
                        full_nm = f"LDPC5G.{d}"
                        require(full_nm not in declared_core_list,
                                f"Duplicate structural Lean theorem declaration: {full_nm}")
                        declared_core_list.append(full_nm)
                col0_lines = [ln for ln in cleaned.splitlines() if ln and not ln[0].isspace()]
                exp_col0 = EXPECTED_CORE_COL0_PREFIXES if rel == "LDPC5G/Core.lean" else EXPECTED_THEOREMS_COL0_PREFIXES
                if len(col0_lines) != len(exp_col0):
                    exp_thms = [nm for k, nm in exp_tl if k == "theorem"]
                    got_thms = [nm for k, nm in all_tl if k == "theorem"]
                    extra_t = [f"LDPC5G.{nm}" for nm in got_thms if nm not in exp_thms]
                    require(not extra_t, f"Unexpected extra Lean core theorem declarations: {extra_t}")
                    raise AuditError(f"Unexpected top-level structural declaration count in {rel}: got {len(col0_lines)} != {len(exp_col0)}")
                for c_ln, pref in zip(col0_lines, exp_col0):
                    ok_pref = (c_ln == pref) if not pref.endswith(" ") else c_ln.startswith(pref)
                    require(ok_pref, f"Unexpected top-level structural item in {rel}: {c_ln[:80]!r} (expected {pref!r})")
                require(all_tl == exp_tl,
                        f"Structural theorem/lemma inventory mismatch in {rel}: got {all_tl} != {exp_tl}")
                m_ind = re.search(
                    r"^[ \t]+(?:@\[[^\]]*\][ \t]*)*(?:(?:public|private|protected|noncomputable|partial|unsafe|scoped|local)[ \t]+)*(?:def|abbrev|structure|inductive|class|instance|opaque|axiom|constant|example|macro|syntax|elab|notation)\b",
                    cleaned, flags=re.M,
                )
                if m_ind is not None:
                    raise AuditError(f"Unexpected indented structural declaration in {rel}: {m_ind.group(0).strip()!r}")
                for m_cs in re.finditer(r"^\s*(?:public\s+)?theorem\s+([A-Za-z0-9_']+)(.*?):=\s*by\b", cleaned, flags=re.M | re.S):
                    full_nm = f"LDPC5G.{m_cs.group(1)}"
                    if full_nm in EXPECTED_CORE_SIGNATURES:
                        got_sig = " ".join(m_cs.group(2).split())
                        require(got_sig == EXPECTED_CORE_SIGNATURES[full_nm],
                                f"Structural Lean proposition mismatch for {full_nm}: got {got_sig[:90]!r}")
                        verified_core_sigs.add(full_nm)
            elif rel == "LDPC5G/Witnesses.lean":
                decls = re.findall(r"\b(?:theorem|lemma)\s+([^\s:({\[]+)", cleaned)
                for d in decls:
                    full_nm = f"LDPC5G.Witnesses.{d}"
                    require(full_nm not in declared_witnesses_list,
                            f"Duplicate witness Lean theorem declaration: {full_nm}")
                    declared_witnesses_list.append(full_nm)

    tm = load_json_strict(os.path.join(lean_dir, "theorems_manifest.json"))
    core_list = tm.get("core_theorems")
    wit_list = tm.get("witness_theorems")
    require(isinstance(core_list, list) and isinstance(wit_list, list), "Malformed theorems_manifest.json")
    require(len(core_list) == len(set(core_list)), "Duplicate theorem in manifest core_theorems")
    require(set(core_list) == set(EXPECTED_CORE_THEOREMS),
            f"Manifest core_theorems mismatch")
    require(len(wit_list) == len(set(wit_list)) and set(wit_list) == set(EXPECTED_WITNESS_THEOREMS),
            f"Manifest witness_theorems does not match exact expected 60 witness declarations")
    require(set(core_list).isdisjoint(set(wit_list)), "Overlap between core_theorems and witness_theorems")
    require(is_strict_int(tm.get("distinct_matrix_support_pairs")) and tm.get("distinct_matrix_support_pairs") == 58,
            f"Manifest distinct_matrix_support_pairs={tm.get('distinct_matrix_support_pairs')!r} != strict int 58")
    require(tm.get("duplicate_matrix_support_groups") == EXPECTED_DUPLICATE_WITNESS_GROUPS,
            f"Manifest duplicate_matrix_support_groups mismatch")

    # Enforce EXACT equality (no missing, no extra, no duplicate) of structural & witness declarations!
    declared_core = set(declared_core_list)
    declared_witnesses = set(declared_witnesses_list)
    missing_core_decls = set(core_list) - declared_core
    require(not missing_core_decls, f"Missing Lean core theorem declarations: {sorted(missing_core_decls)}")
    extra_core_decls = declared_core - set(core_list)
    require(not extra_core_decls, f"Unexpected extra Lean core theorem declarations: {sorted(extra_core_decls)}")
    missing_core_sigs = set(EXPECTED_CORE_SIGNATURES) - verified_core_sigs
    require(not missing_core_sigs, f"Structural Lean proposition missing or altered: {sorted(missing_core_sigs)}")
    require(seen_lean_modules == EXPECTED_LEAN_MODULES,
            f"Lean module inventory mismatch: got {sorted(seen_lean_modules)} != {sorted(EXPECTED_LEAN_MODULES)}")
    for s_rel, exp_sha in EXPECTED_STRUCTURAL_SHA256.items():
        got_sha = structural_raw_hashes.get(s_rel)
        require(got_sha == exp_sha,
                f"Frozen structural Lean source digest mismatch for {s_rel}: {got_sha} != {exp_sha}")

    # Validate root module LDPC5G.lean imports Core, Theorems, and Witnesses!
    root_mod_cleaned = strip_lean_comments(open(os.path.join(lean_dir, "LDPC5G.lean")).read())
    root_imports = re.findall(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)\s*$", root_mod_cleaned, flags=re.M)
    for req_imp in ("LDPC5G.Core", "LDPC5G.Theorems", "LDPC5G.Witnesses"):
        require(req_imp in root_imports, f"LDPC5G.lean missing required import {req_imp}")
    missing_wit_decls = set(wit_list) - declared_witnesses
    require(not missing_wit_decls, f"Missing Lean witness theorem declarations: {sorted(missing_wit_decls)}")
    extra_wit_decls = declared_witnesses - set(wit_list)
    require(not extra_wit_decls, f"Unexpected extra Lean witness theorem declarations: {sorted(extra_wit_decls)}")

    # Complete-consumption restricted-grammar parser for LDPC5G/Witnesses.lean:
    # rejects unsupported syntax (constructor angle brackets, type annotations, .map expressions,
    # trailing tokens, OOB coordinates, or altered theorem propositions) AND validates byte-identical
    # regeneration from data/ + results/ when root_dir is supplied!
    wit_cleaned = strip_lean_comments(open(os.path.join(lean_dir, "LDPC5G/Witnesses.lean")).read())
    strict_pair_list_re = re.compile(
        r"^\s*(?:\(\s*\d+\s*,\s*\d+\s*\)\s*(?:,\s*\(\s*\d+\s*,\s*\d+\s*\)\s*)*)?$"
    )
    pair_tok_re = re.compile(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)")

    def parse_strict_pair_list(inner_text, ctx):
        require(strict_pair_list_re.match(inner_text) is not None,
                f"Unsupported Lean list syntax in {ctx}: {inner_text.strip()[:80]!r}")
        return [(int(a), int(b)) for a, b in pair_tok_re.findall(inner_text)]

    # 1. Resolve all `def tbl_... : Fin <m> -> List (Nat x Nat)` with complete consumption
    tbl_defs = {}
    tbl_matches = list(re.finditer(
        r"^\s*def\s+(tbl_[A-Za-z0-9_']+)\s*:\s*Fin\s+(\d+)\s*→\s*List\s*\(Nat\s*×\s*Nat\)",
        wit_cleaned, flags=re.M
    ))
    row_clause_re = re.compile(r"\|\s*⟨\s*(\d+)\s*,\s*_\s*⟩\s*=>\s*\[([^\]]*)\]", flags=re.S)
    for idx_t, mt in enumerate(tbl_matches):
        t_id = mt.group(1)
        m_decl = int(mt.group(2))
        seg_start = mt.end()
        nxt = re.search(r"^\s*(?:def|theorem|end)\b", wit_cleaned[seg_start:], flags=re.M)
        seg = wit_cleaned[seg_start:seg_start + nxt.start()] if nxt else wit_cleaned[seg_start:]
        # Verify complete consumption of table body (only `| <r, _> => [...]` clauses allowed)
        leftover = row_clause_re.sub("", seg).strip()
        require(leftover == "",
                f"Unconsumed or unsupported syntax in Lean table {t_id}: {leftover[:80]!r}")
        row_map = {}
        for mr in row_clause_re.finditer(seg):
            r_idx = int(mr.group(1))
            raw_entries = parse_strict_pair_list(mr.group(2), f"Lean table {t_id} row {r_idx}")
            seen_cols = {}
            for c_val, v_val in raw_entries:
                require(c_val not in seen_cols,
                        f"Duplicate shadowed column {c_val} in Lean table {t_id} row {r_idx}")
                seen_cols[c_val] = v_val
            require(r_idx not in row_map, f"Duplicate row {r_idx} in Lean table {t_id}")
            row_map[r_idx] = seen_cols
        require(set(row_map.keys()) == set(range(m_decl)),
                f"Lean table {t_id} row set {sorted(row_map.keys())} != expected 0..{m_decl - 1}")
        resolved_rows = tuple(row_map[r] for r in range(m_decl))
        require(t_id not in tbl_defs, f"Duplicate Lean table definition {t_id}")
        tbl_defs[t_id] = (m_decl, resolved_rows)

    # 2. Resolve all `def supp_... : List (Nat x Nat) := [...]` with complete consumption (no .map / ++ / trailing expr!)
    supp_defs = {}
    supp_matches = list(re.finditer(
        r"^\s*def\s+(supp_[A-Za-z0-9_']+)\s*:\s*List\s*\(Nat\s*×\s*Nat\)\s*:=",
        wit_cleaned, flags=re.M
    ))
    for ms in supp_matches:
        sname = ms.group(1)
        seg_start = ms.end()
        nxt = re.search(r"^\s*(?:def|theorem|end)\b", wit_cleaned[seg_start:], flags=re.M)
        seg = (wit_cleaned[seg_start:seg_start + nxt.start()] if nxt else wit_cleaned[seg_start:]).strip()
        m_lit = re.fullmatch(r"\[([^\]]*)\]", seg, flags=re.S)
        require(m_lit is not None,
                f"Unsupported Lean support expression in {sname} (must be literal list): {seg[:80]!r}")
        coords = tuple(parse_strict_pair_list(m_lit.group(1), f"Lean support {sname}"))
        require(len(coords) > 0, f"Empty support list in Witnesses.lean for {sname}")
        require(len(coords) == len(set(coords)), f"Duplicate coordinate in Lean support {sname}")
        require(sname not in supp_defs, f"Duplicate support definition {sname} in Witnesses.lean")
        supp_defs[sname] = coords

    # 3. Parse COMPLETE witness theorem propositions & proof skeletons!
    full_thm_re = re.compile(
        r"theorem\s+([A-Za-z0-9_']+)\s*:\s*"
        r"let\s+H\s*:=\s*qcFromTable\s*\(m\s*:=\s*(\d+)\)\s*\(n\s*:=\s*(\d+)\)\s*\(Z\s*:=\s*(\d+)\)\s*([A-Za-z0-9_']+)\s*"
        r"let\s+c\s*:=\s*ofSupport\s+(\d+)\s+(\d+)\s+([A-Za-z0-9_']+)\s*"
        r"IsCodeword\s+H\s*\(by\s+decide\)\s*c\s*∧\s*hammingWeight\s+c\s*=\s*(\d+)\s*∧\s*puncWeight\s+c\s*=\s*(\d+)\s*:=\s*by\s*"
        r"refine\s*⟨sparse_check_sound\s+([A-Za-z0-9_']+)\s*\(by\s+decide\)\s*([A-Za-z0-9_']+)\s*\(by\s+decide\)\s*\(by\s+decide\)\s*,\s*\?_\s*,\s*\?_\s*⟩\s*"
        r"·\s*exact\s*\(hammingWeight_ofSupport\s*\(n\s*:=\s*(\d+)\)\s*\(Z\s*:=\s*(\d+)\)\s*([A-Za-z0-9_']+)\s*\(by\s+decide\)\)\.trans\s+rfl\s*"
        r"·\s*exact\s*\(puncWeight_ofSupport\s*\(n\s*:=\s*(\d+)\)\s*\(Z\s*:=\s*(\d+)\)\s*([A-Za-z0-9_']+)\s*\(by\s+decide\)\)\.trans\s+rfl",
        flags=re.S
    )
    pair_groups = {}
    for m_thm in full_thm_re.finditer(wit_cleaned):
        tname = f"LDPC5G.Witnesses.{m_thm.group(1)}"
        m_val, n_val, z_val, tbl_name = int(m_thm.group(2)), int(m_thm.group(3)), int(m_thm.group(4)), m_thm.group(5)
        n2_val, z2_val, sname = int(m_thm.group(6)), int(m_thm.group(7)), m_thm.group(8)
        wt_claim, punc_claim = int(m_thm.group(9)), int(m_thm.group(10))
        prf_tbl, prf_supp = m_thm.group(11), m_thm.group(12)
        nh_val, zh_val, sh_name = int(m_thm.group(13)), int(m_thm.group(14)), m_thm.group(15)
        np_val, zp_val, sp_name = int(m_thm.group(16)), int(m_thm.group(17)), m_thm.group(18)

        require(n_val == n2_val == nh_val == np_val and z_val == z2_val == zh_val == zp_val,
                f"Witnesses.lean dimension mismatch in {tname}")
        require(tbl_name == prf_tbl and sname == prf_supp == sh_name == sp_name,
                f"Witnesses.lean proof reference mismatch in {tname}")
        require(tbl_name in tbl_defs, f"Missing table definition {tbl_name} referenced by {tname}")
        require(sname in supp_defs, f"Missing support definition {sname} referenced by {tname}")
        m_decl, resolved_rows = tbl_defs[tbl_name]
        require(m_decl == m_val, f"Table {tbl_name} row count {m_decl} != theorem m={m_val} in {tname}")
        for r_i, row_dict in enumerate(resolved_rows):
            for c_val in row_dict:
                require(0 <= c_val < n_val, f"Out-of-range column {c_val} >= {n_val} in Lean table {tbl_name} row {r_i}")

        # Exact coordinate bounds check WITHOUT modulo reduction!
        coords = supp_defs[sname]
        for b_c, p_c in coords:
            require(0 <= b_c < n_val and 0 <= p_c < z_val,
                    f"Out-of-range coordinate ({b_c}, {p_c}) in Lean support {sname} (expected b<{n_val}, p<{z_val})")
        actual_wt = len(coords)
        actual_punc = sum(1 for b_c, _ in coords if b_c >= 2)
        require(wt_claim == actual_wt and punc_claim == actual_punc,
                f"Witness theorem {tname} claimed weights ({wt_claim},{punc_claim}) != support weights ({actual_wt},{actual_punc})")

        # Bind EVERY witness theorem (regardless of table alias name!) to canonical BG, ls, Z, dimensions & ETSI CSV
        m_nm = re.match(r"^LDPC5G\.Witnesses\.bg([12])_ls([0-7])_Z(\d+)_(?:punc)?(?:E(\d+)|S7)_", tname)
        require(m_nm is not None, f"Witness theorem {tname} does not match canonical naming contract")
        bg_exp, ls_exp, z_exp = int(m_nm.group(1)), int(m_nm.group(2)), int(m_nm.group(3))
        m_exp = int(m_nm.group(4)) if m_nm.group(4) is not None else 4
        n_exp = (22 if bg_exp == 1 else 10) + m_exp
        require(m_val == m_exp and n_val == n_exp and z_val == z_exp,
                f"Witness theorem {tname} dimensions (m={m_val},n={n_val},Z={z_val}) != expected ({m_exp},{n_exp},{z_exp})")
        if bg1 is not None and bg2 is not None:
            src_tbl = bg1 if bg_exp == 1 else bg2
            for r_i in range(m_exp):
                exp_row_dict = {c: shs[ls_exp] for (rr, c), shs in src_tbl.items() if rr == r_i}
                require(resolved_rows[r_i] == exp_row_dict,
                        f"Witness theorem {tname} table {tbl_name} row {r_i} differs from canonical ETSI TS 38.212 CSV")

        norm_matrix = tuple(
            tuple(sorted((c, v % z_val) for c, v in row_dict.items()))
            for row_dict in resolved_rows
        )
        exact_support = tuple(sorted(coords))
        ident = (m_val, n_val, z_val, norm_matrix, exact_support)
        pair_groups.setdefault(ident, []).append(tname)

    parsed_wit_names = {t for grp in pair_groups.values() for t in grp}
    require(parsed_wit_names == set(wit_list),
            f"Parsed witness signatures in Witnesses.lean mismatch manifest (missing={sorted(set(wit_list) - parsed_wit_names)})")
    # Complete-document consumption check on Witnesses.lean: strip header, matched defs/theorems, footer -> MUST be empty!
    doc_rem = wit_cleaned
    doc_rem = re.sub(r"^\s*module\b", "", doc_rem, count=1, flags=re.M)
    doc_rem = re.sub(r"^\s*public\s+import\s+LDPC5G\.Core\b", "", doc_rem, count=1, flags=re.M)
    doc_rem = re.sub(r"^\s*public\s+import\s+LDPC5G\.Theorems\b", "", doc_rem, count=1, flags=re.M)
    doc_rem = re.sub(r"^\s*@\[expose\]\s+public\s+section\b", "", doc_rem, count=1, flags=re.M)
    doc_rem = re.sub(r"^\s*namespace\s+LDPC5G\.Witnesses\b", "", doc_rem, count=1, flags=re.M)
    doc_rem = re.sub(r"^\s*end\s+LDPC5G\.Witnesses\b", "", doc_rem, count=1, flags=re.M)
    doc_rem = re.sub(r"^\s*end\s*$", "", doc_rem, count=1, flags=re.M)
    doc_rem = full_thm_re.sub("", doc_rem)
    doc_rem = re.sub(
        r"^\s*def\s+supp_[A-Za-z0-9_']+\s*:\s*List\s*\(Nat\s*×\s*Nat\)\s*:=\s*\[[^\]]*\]",
        "", doc_rem, flags=re.M | re.S
    )
    doc_rem = re.sub(
        r"^\s*def\s+tbl_[A-Za-z0-9_']+\s*:\s*Fin\s+\d+\s*→\s*List\s*\(Nat\s*×\s*Nat\)(?:\s*\|\s*⟨\s*\d+\s*,\s*_\s*⟩\s*=>\s*\[[^\]]*\])+",
        "", doc_rem, flags=re.M | re.S
    )
    require(doc_rem.strip() == "",
            f"Unconsumed syntax or extra declaration/tactic in LDPC5G/Witnesses.lean: {doc_rem.strip()[:100]!r}")
    recomputed_distinct = len(pair_groups)
    recomputed_dups = sorted(sorted(grp) for grp in pair_groups.values() if len(grp) > 1)
    require(recomputed_distinct == 58 and recomputed_distinct == tm["distinct_matrix_support_pairs"],
            f"Recomputed distinct Lean witness pairs={recomputed_distinct} != expected 58")
    require(recomputed_dups == EXPECTED_DUPLICATE_WITNESS_GROUPS,
            f"Recomputed duplicate Lean witness groups={recomputed_dups} != expected {EXPECTED_DUPLICATE_WITNESS_GROUPS}")

    # Parse exact non-commented `#print axioms <name>` directives in CheckAxioms.lean
    ca_cleaned = strip_lean_comments(open(os.path.join(lean_dir, "CheckAxioms.lean")).read())
    printed_axioms = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", ca_cleaned, flags=re.M)
    require(len(printed_axioms) == len(set(printed_axioms)), "Duplicate #print axioms directive in CheckAxioms.lean")
    require(set(printed_axioms) == set(core_list) | set(wit_list),
            f"CheckAxioms.lean directives mismatch manifest (missing={sorted((set(core_list)|set(wit_list)) - set(printed_axioms))})")
    # When root_dir is supplied, verify byte-identical regeneration of generated Lean files in isolation!
    if root_dir is not None:
        gen_script = os.path.join(lean_dir, "generate_witnesses.py")
        require(os.path.isfile(gen_script), "Missing lean/generate_witnesses.py")
        with tempfile.TemporaryDirectory() as td_gen:
            shutil.copytree(os.path.join(root_dir, "data"), os.path.join(td_gen, "data"))
            shutil.copytree(os.path.join(root_dir, "results"), os.path.join(td_gen, "results"))
            os.makedirs(os.path.join(td_gen, "lean/LDPC5G"), exist_ok=True)
            shutil.copy2(gen_script, os.path.join(td_gen, "lean/generate_witnesses.py"))
            r_gen = subprocess.run(
                [sys.executable, "-B", os.path.join(td_gen, "lean/generate_witnesses.py")],
                cwd=td_gen, capture_output=True, text=True
            )
            require(r_gen.returncode == 0, f"Lean generator failed during byte-identity check: {r_gen.stderr}")
            for rel_gen in ("LDPC5G.lean", "LDPC5G/Witnesses.lean", "CheckAxioms.lean", "theorems_manifest.json"):
                shipped_b = open(os.path.join(lean_dir, rel_gen), "rb").read()
                regen_b = open(os.path.join(td_gen, "lean", rel_gen), "rb").read()
                require(shipped_b == regen_b,
                        f"Shipped lean/{rel_gen} is not byte-identical to regenerated output")
        # Mandatory strict reconciliation of stored Lean kernel receipts when root_dir is supplied!
        lc_log = os.path.join(root_dir, "verify_receipts/lean/leanchecker_fresh.log")
        require(os.path.isfile(lc_log),
                "Missing required Lean kernel receipt: verify_receipts/lean/leanchecker_fresh.log")
        h_src = hashlib.sha256()
        for rel_s in ("lean-toolchain", "LDPC5G.lean", "CheckAxioms.lean", "LDPC5G/Core.lean", "LDPC5G/Theorems.lean", "LDPC5G/Witnesses.lean"):
            h_src.update(open(os.path.join(lean_dir, rel_s), "rb").read())
        live_src_sha = h_src.hexdigest()

        lc_lines = [ln.strip() for ln in open(lc_log).read().splitlines() if ln.strip()]
        pass_matches = []
        replay_headers = 0
        ndjson_digests = []
        for ln in lc_lines:
            if ln == "replaying LDPC5G with --fresh":
                replay_headers += 1
            else:
                m_nd = re.fullmatch(r"LEANEXPORT_NDJSON_SHA256: ([0-9a-f]{64})", ln)
                if m_nd is not None:
                    ndjson_digests.append(m_nd.group(1))
                    continue
                m_lc = re.fullmatch(r"LEANCHECKER_FRESH_PASS: exit_code=0 toolchain=(\S+) sources_sha256=([0-9a-f]{64})", ln)
                require(m_lc is not None,
                        f"Unrecognized or contradictory record in leanchecker_fresh.log: {ln!r}")
                pass_matches.append((m_lc.group(1), m_lc.group(2)))
        require(replay_headers == 1, f"Expected exactly 1 replay header in leanchecker_fresh.log, got {replay_headers}")
        require(len(pass_matches) == 1,
                f"Expected exactly 1 affirmative LEANCHECKER_FRESH_PASS verdict in leanchecker_fresh.log, got {len(pass_matches)}")
        require(len(ndjson_digests) == 1,
                f"Expected exactly 1 LEANEXPORT_NDJSON_SHA256 digest in leanchecker_fresh.log, got {len(ndjson_digests)}")
        require(ndjson_digests[0] == EXPECTED_NDJSON_SHA256,
                f"Unexpected LEANEXPORT_NDJSON_SHA256 in leanchecker_fresh.log: {ndjson_digests[0]} != {EXPECTED_NDJSON_SHA256}")
        lc_tc, lc_sha = pass_matches[0]
        require(lc_tc == EXPECTED_TOOLCHAIN,
                f"leanchecker_fresh.log toolchain {lc_tc!r} != {EXPECTED_TOOLCHAIN!r}")
        require(lc_sha == live_src_sha,
                f"Stale Lean source digest in leanchecker_fresh.log: {lc_sha} != live {live_src_sha}")

        # Validate stored axioms.log with strict non-empty duplicate-free grammar & permitted-axiom allowlist!
        ax_log = os.path.join(root_dir, "verify_receipts/lean/axioms.log")
        require(os.path.isfile(ax_log), "Missing required Lean axiom receipt: verify_receipts/lean/axioms.log")
        allowed_ax = {"propext", "Classical.choice", "Quot.sound"}
        pat_ax_dep = re.compile(r"^'([A-Za-z0-9_.']+)' depends on axioms: \[([A-Za-z0-9_.']+(?:, [A-Za-z0-9_.']+)*)\]$")
        pat_ax_none = re.compile(r"^'([A-Za-z0-9_.']+)' does not depend on any axioms$")
        ax_found = {}
        for ln in open(ax_log).read().splitlines():
            st_ln = ln.strip()
            if not st_ln:
                continue
            m1 = pat_ax_dep.fullmatch(st_ln)
            m2 = pat_ax_none.fullmatch(st_ln)
            require(m1 is not None or m2 is not None, f"Malformed or unrecognized line in verify_receipts/lean/axioms.log: {st_ln!r}")
            t_nm = m1.group(1) if m1 else m2.group(1)
            require(t_nm not in ax_found, f"Duplicate axiom report in axioms.log for {t_nm}")
            if m1:
                raw_axs = m1.group(2).split(", ")
                require(len(raw_axs) == len(set(raw_axs)), f"Repeated axiom entry in axioms.log for {t_nm}: {raw_axs}")
                axs = set(raw_axs)
            else:
                axs = set()
            bad_ax = axs - allowed_ax
            require(not bad_ax, f"Forbidden axioms in axioms.log for {t_nm}: {sorted(bad_ax)}")
            ax_found[t_nm] = axs
        require(set(ax_found.keys()) == (declared_core | declared_witnesses),
                f"axioms.log theorem inventory mismatch (missing={sorted((declared_core | declared_witnesses) - set(ax_found))})")

        # Validate mandatory canonical stored lake_build.log (strict decimal duration, unique closed modules, consistent jobs)
        lb_log = os.path.join(root_dir, "verify_receipts/lean/lake_build.log")
        require(os.path.isfile(lb_log), "Missing required Lean build receipt: verify_receipts/lean/lake_build.log")
        expected_mods = {"LDPC5G.Core", "LDPC5G.Theorems", "LDPC5G.Witnesses", "LDPC5G"}
        built_mods_list = []
        job_steps = []
        job_totals = set()
        completed_jobs = []
        for ln in open(lb_log).read().splitlines():
            st_ln = ln.strip()
            if not st_ln:
                continue
            m_b = re.fullmatch(r"✔ \[([1-9][0-9]*)/([1-9][0-9]*)\] Built ([A-Za-z0-9_.']+) \(([0-9]+(?:\.[0-9]+)?)(?:ms|s)\)", st_ln)
            if m_b:
                j_idx, j_tot, mod_nm = int(m_b.group(1)), int(m_b.group(2)), m_b.group(3)
                require(1 <= j_idx <= j_tot, f"Invalid job progress [{j_idx}/{j_tot}] in lake_build.log")
                require(mod_nm in expected_mods, f"Unexpected module {mod_nm!r} in canonical lake_build.log")
                require(mod_nm not in built_mods_list, f"Duplicate module build record {mod_nm!r} in lake_build.log")
                built_mods_list.append(mod_nm)
                job_steps.append(j_idx)
                job_totals.add(j_tot)
            else:
                m_done = re.fullmatch(r"Build completed successfully \(([1-9][0-9]*) jobs\)\.", st_ln)
                require(m_done is not None, f"Malformed or unrecognized line in verify_receipts/lean/lake_build.log: {st_ln!r}")
                completed_jobs.append(int(m_done.group(1)))
        require(set(built_mods_list) == expected_mods and len(built_mods_list) == 4,
                f"Incomplete canonical lake_build.log modules: {built_mods_list}")
        require(len(completed_jobs) == 1 and len(job_totals) == 1 and completed_jobs[0] in job_totals,
                f"Inconsistent job accounting in lake_build.log: totals={sorted(job_totals)}, completed={completed_jobs}")
        require(job_steps == sorted(job_steps) and len(set(job_steps)) == len(job_steps),
                f"Non-monotonic job indices in lake_build.log: {job_steps}")

        nan_log = os.path.join(root_dir, "verify_receipts/lean/nanoda.log")
        require(os.path.isfile(nan_log), "Missing required external kernel receipt: verify_receipts/lean/nanoda.log")
        allowed_nan_ax = {
            "axiom propext {a b : Prop} : Iff a b → Eq a b",
            "axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)",
            "axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α",
        }
        nan_ax_seen = []
        nan_checked = []
        for ln in open(nan_log).read().splitlines():
            st_ln = ln.strip()
            if not st_ln:
                continue
            if st_ln in allowed_nan_ax:
                nan_ax_seen.append(st_ln)
            else:
                m_nc = re.fullmatch(r"Checked ([1-9][0-9]*) declarations with no errors", st_ln)
                require(m_nc is not None, f"Unrecognized line in verify_receipts/lean/nanoda.log: {st_ln!r}")
                nan_checked.append(int(m_nc.group(1)))
        require(len(nan_ax_seen) == 3 and set(nan_ax_seen) == allowed_nan_ax
                and nan_checked == [EXPECTED_NANODA_DECL_COUNT],
                f"Invalid nanoda.log verdict (axioms={len(nan_ax_seen)}, checked={nan_checked})")

        cr_log = os.path.join(root_dir, "verify_receipts/lean/con_ron.log")
        require(os.path.isfile(cr_log), "Missing required external kernel receipt: verify_receipts/lean/con_ron.log")
        cr_diag_count = 0
        cr_accepted = []
        for ln in open(cr_log).read().splitlines():
            st_ln = ln.strip()
            if not st_ln:
                continue
            if st_ln == EXPECTED_CON_RON_DIAG:
                cr_diag_count += 1
                continue
            m_cr = re.fullmatch(r"con-ron: accepted ([1-9][0-9]*) declarations \(--verified\)", st_ln)
            require(m_cr is not None, f"Unrecognized line in verify_receipts/lean/con_ron.log: {st_ln!r}")
            cr_accepted.append(int(m_cr.group(1)))
        require(cr_diag_count == 1 and cr_accepted == [EXPECTED_CON_RON_DECL_COUNT],
                f"Invalid con_ron.log verdict (diag={cr_diag_count}, accepted={cr_accepted})")

    return len(declared_core_list) + len(declared_witnesses_list), recomputed_distinct


def verify_prover_a_replay_match(key, orig_doc, max_st, rep_doc, bg1, bg2, verified_d_core_map):
    """Validate replayed Prover A receipt schema, exact instance, cutoff, branches, and deterministic UNSAT vector."""
    rep_spec = {
        "bg": orig_doc["bg"], "ls": orig_doc["ls"], "Z": orig_doc["Z"],
        "layers": orig_doc["layers"], "mode": orig_doc["mode"],
        "subcols": orig_doc["subcols"], "expected_d_core": orig_doc["d_core_assumption"],
        "expected_lb": max_st["w"] + 1,
    }
    verify_prover_a_receipt(f"{key}_replay", rep_doc, bg1, bg2, spec=rep_spec, verified_d_core_map=verified_d_core_map)
    require(rep_doc["search_wmin"] == max_st["w"] and rep_doc["search_wmax"] == max_st["w"],
            f"Native replay cutoff mismatch on Prover A {key}: [{rep_doc['search_wmin']},{rep_doc['search_wmax']}] != [{max_st['w']},{max_st['w']}]")
    require(len(rep_doc["steps"]) == 1, f"Native replay expected 1 step on Prover A {key}, got {len(rep_doc['steps'])}")
    st_rep = rep_doc["steps"][0]
    require(st_rep["w"] == max_st["w"] and st_rep["found"] is False,
            f"Native replay step mismatch on Prover A {key} w={max_st['w']}")
    require(st_rep["expected_branches"] == max_st["expected_branches"] and st_rep["completed_branches"] == max_st["completed_branches"],
            f"Native replay branch-count mismatch on Prover A {key} w={max_st['w']}")
    require(st_rep["nodes"] == max_st["nodes"] and st_rep["nodes_per_b0"] == max_st["nodes_per_b0"],
            f"Native replay node-vector mismatch on Prover A {key} w={max_st['w']}")


def verify_prover_b2_replay_match(key, orig_doc, rep_doc, verified_d_core_map):
    """Validate replayed Prover B2 receipt schema, exact instance, cutoff, branches, and deterministic UNSAT vector."""
    rep_spec = {
        "bg": orig_doc["bg"], "ls": orig_doc["ls"], "Z": orig_doc["Z"],
        "layers": orig_doc["layers"], "W": orig_doc["W"],
        "subcols": orig_doc["subcols"], "expected_d_core": orig_doc["d_core_assumption"],
    }
    verify_prover_b2_receipt(f"{key}_replay", rep_doc, spec=rep_spec, verified_d_core_map=verified_d_core_map)
    require(rep_doc["expected_branches"] == orig_doc["expected_branches"] and rep_doc["completed_branches"] == orig_doc["completed_branches"],
            f"Native replay branch-count mismatch on Prover B2 {key}")
    require(rep_doc["found"] is False and rep_doc["total_nodes"] == orig_doc["total_nodes"] and rep_doc["nodes_per_b0"] == orig_doc["nodes_per_b0"],
            f"Native replay node-vector mismatch on Prover B2 {key}")


def verify_lrat_replay_match(key, orig_doc, rep_doc, b1_mod, data_dir):
    """Validate replayed Prover B1 LRAT receipt schema, exact branch count/order, CNF & LRAT digests."""
    rep_spec = {
        "bg": orig_doc["bg"], "ls": orig_doc["ls"], "Z": orig_doc["Z"],
        "layers": orig_doc["layers"], "W": orig_doc["W"], "subcols": orig_doc["subcols"],
    }
    verify_prover_b1_lrat_receipt(f"{key}_replay", rep_doc, b1_mod, data_dir, spec=rep_spec)
    orig_br = orig_doc["b0_results"]
    rep_br = rep_doc["b0_results"]
    require(len(rep_br) == len(orig_br),
            f"Live LRAT replay branch count mismatch on {key}: {len(rep_br)} != {len(orig_br)}")
    for orig_b, rep_b in zip(orig_br, rep_br, strict=True):
        require(orig_b["b0"] == rep_b["b0"],
                f"Live LRAT replay branch ordering mismatch on {key}: {rep_b['b0']} != {orig_b['b0']}")
        require(orig_b["cnf_sha256"] == rep_b["cnf_sha256"],
                f"Live LRAT replay cnf_sha256 mismatch on {key} b0={orig_b['b0']}")
        require(orig_b["lrat_bytes"] == rep_b["lrat_bytes"] and orig_b["lrat_sha256"] == rep_b["lrat_sha256"],
                f"Live LRAT replay proof digest mismatch on {key} b0={orig_b['b0']}")
    return len(rep_br)


def replay_native_searches(root_dir, bg1, bg2, results_map, verified_d_core_map, prover_a_bin, prover_b2_bin, max_nodes):
    """Live native replay mode (--replay-native): runs Prover A & Prover B2 and checks full schema + bit-exact UNSAT vectors."""
    data_dir = os.path.join(root_dir, "data")
    replayed_a = 0
    replayed_b2 = 0
    with tempfile.TemporaryDirectory() as td:
        for key, doc in sorted(results_map.items()):
            rt = doc.get("receipt_type")
            if rt == "prover_a_search" and prover_a_bin and not key.startswith("proverA_llvm23_"):
                max_st = select_max_weight_unsat_step(doc)
                if max_st is None:
                    continue
                if max_nodes > 0 and max_st["nodes"] > max_nodes:
                    continue
                out_p = os.path.join(td, f"{key}_replay.json")
                cmd = [
                    prover_a_bin, "--data", data_dir, "--mode", doc["mode"],
                    "--bg", str(doc["bg"]), "--ls", str(doc["ls"]), "--Z", str(doc["Z"]),
                    "--layers", str(doc["layers"]), "--d-core", str(doc["d_core_assumption"]),
                    "--wmin", str(max_st["w"]), "--wmax", str(max_st["w"]),
                    "--threads", "4", "--json-out", out_p,
                ]
                if doc["subcols"]:
                    cmd += ["--subcols", ",".join(str(x) for x in doc["subcols"])]
                r = subprocess.run(cmd, capture_output=True, text=True)
                require(r.returncode == 0, f"Native replay Prover A failed on {key}: {r.stderr}")
                rep = load_json_strict(out_p)
                verify_prover_a_replay_match(key, doc, max_st, rep, bg1, bg2, verified_d_core_map)
                replayed_a += 1
            elif rt == "prover_b2_search" and prover_b2_bin:
                if max_nodes > 0 and doc["total_nodes"] > max_nodes:
                    continue
                out_p = os.path.join(td, f"{key}_replay.json")
                cmd = [
                    prover_b2_bin, "--data", data_dir,
                    "--bg", str(doc["bg"]), "--ls", str(doc["ls"]), "--Z", str(doc["Z"]),
                    "--layers", str(doc["layers"]), "--W", str(doc["W"]),
                    "--d-core", str(doc["d_core_assumption"]),
                    "--threads", "4", "--json-out", out_p,
                ]
                if doc["subcols"]:
                    cmd += ["--subcols", ",".join(str(x) for x in doc["subcols"])]
                r = subprocess.run(cmd, capture_output=True, text=True)
                require(r.returncode == 0, f"Native replay Prover B2 failed on {key}: {r.stderr}")
                rep = load_json_strict(out_p)
                verify_prover_b2_replay_match(key, doc, rep, verified_d_core_map)
                replayed_b2 += 1
    return replayed_a, replayed_b2


def replay_lrat_suites(root_dir, results_map, b1_mod, b1_path, cadical_bin, lrat_bin, max_Z):
    """Live SAT/LRAT replay mode (--replay-lrat): regenerates & strictly verifies proofs via CaDiCaL + lrat-check."""
    require(cadical_bin and lrat_bin, "--replay-lrat requires both cadical and lrat-check executables")
    data_dir = os.path.join(root_dir, "data")
    replayed_suites = 0
    replayed_branches = 0
    with tempfile.TemporaryDirectory() as td:
        for key, doc in sorted(results_map.items()):
            if doc.get("receipt_type") != "prover_b1_lrat":
                continue
            if max_Z > 0 and doc["Z"] > max_Z:
                continue
            out_p = os.path.join(td, f"{key}_replay.json")
            cmd = [
                sys.executable, "-B", b1_path, "--data", data_dir,
                "--bg", str(doc["bg"]), "--ls", str(doc["ls"]), "--Z", str(doc["Z"]),
                "--layers", str(doc["layers"]), "--W", str(doc["W"]),
                "--cadical", cadical_bin, "--lrat-check", lrat_bin,
                "--json-out", out_p,
            ]
            if doc["subcols"]:
                cmd += ["--subcols", ",".join(str(x) for x in doc["subcols"])]
            r = subprocess.run(cmd, capture_output=True, text=True)
            require(r.returncode == 0, f"Live LRAT replay failed on {key}: {r.stderr}")
            rep = load_json_strict(out_p)
            replayed_branches += verify_lrat_replay_match(key, doc, rep, b1_mod, data_dir)
            replayed_suites += 1
    return replayed_suites, replayed_branches


def run_tamper_suite(root_dir, bg1, bg2, results_map, verified_d_core_map, b1_mod, b1_path, lrat_bin, cadical_bin):
    """Production-path adversarial tamper-rejection controls (descriptive names, positive controls before live spoofs)."""
    passed = 0
    total = 0
    data_dir = os.path.join(root_dir, "data")

    def expect_audit_error(name, fn, expected_substr=""):
        nonlocal passed, total
        total += 1
        try:
            fn()
        except AuditError as e:
            if expected_substr and expected_substr.lower() not in str(e).lower():
                raise AuditError(f"Tamper control '{name}' raised wrong reason: {e!r} (expected {expected_substr!r})")
            passed += 1
            return
        raise AuditError(f"TAMPER CONTROL FAILED TO REJECT: {name}")

    w384 = results_map["bg1_ls1_Z384_E4"]["witness_core"]
    w192 = results_map["bg1_ls1_Z192_E4"]["witness_core"]
    wp48 = results_map["bg1_ls1_Z48_puncE4"]["witness_core"]
    ws7 = results_map["bg1_ls1_Z192_S7"]["witness_core"]
    wbg2 = results_map["bg2_ls1_Z384_E4"]["witness_core"]

    # --- Category 1: Witness coordinate bit-flips & structural errors (24 controls) ---
    for i in range(len(w384)):
        bad = [list(x) for x in w384]
        bad[i][1] = (bad[i][1] + 1) % 384
        expect_audit_error(f"cat1_bg1_Z384_shift_bit_{i}", lambda b=bad: verify_witness(bg1, 1, 1, 384, b), "parity-check")
    for i in range(6):
        bad = [list(x) for x in wbg2]
        bad[i][1] = (bad[i][1] + 7) % 384
        expect_audit_error(f"cat1_bg2_Z384_shift_bit_{i}", lambda b=bad: verify_witness(bg2, 2, 1, 384, b), "parity-check")
    expect_audit_error("cat1_drop_bit_Z384", lambda: verify_witness(bg1, 1, 1, 384, w384[:-1]), "parity-check")
    expect_audit_error("cat1_add_bit_Z384", lambda: verify_witness(bg1, 1, 1, 384, w384 + [[0, 0]]), "parity-check")
    expect_audit_error("cat1_duplicate_coord", lambda: verify_witness(bg1, 1, 1, 384, w384 + [w384[0]]), "duplicate")
    expect_audit_error("cat1_empty_witness", lambda: verify_witness(bg1, 1, 1, 384, []), "non-empty")
    expect_audit_error("cat1_fractional_coord", lambda: verify_witness(bg1, 1, 1, 384, [[5, 0.5]] + w384[1:]), "non-integer")
    expect_audit_error("cat1_bool_coord", lambda: verify_witness(bg1, 1, 1, 384, [[True, 0]] + w384[1:]), "non-integer")
    expect_audit_error("cat1_oob_pos", lambda: verify_witness(bg1, 1, 1, 384, [[5, 384]] + w384[1:]), "out-of-range")
    expect_audit_error("cat1_verify_witness_bool_bg_id", lambda: verify_witness(bg1, True, 1, 384, w384), "strict int 1 or 2")
    expect_audit_error("cat1_verify_witness_float_bg_id", lambda: verify_witness(bg1, 1.0, 1, 384, w384), "strict int 1 or 2")

    # --- Category 2: Wrong lifting set / lifting size / subcols / shift sign (16 controls) ---
    for wrong_ls in [0, 2, 3, 4, 5, 6, 7]:
        expect_audit_error(f"cat2_wrong_ls_{wrong_ls}", lambda l=wrong_ls: verify_witness(bg1, 1, l, 384, w384), "parity-check")
    for wrong_z in [240, 256, 320, 352]:
        w_mod = [[b, p % wrong_z] for b, p in w384]
        expect_audit_error(f"cat2_wrong_Z_{wrong_z}", lambda wm=w_mod, z=wrong_z: verify_witness(bg1, 1, 1, z, wm), "parity-check")
    expect_audit_error("cat2_wrong_bg_table", lambda: verify_witness(bg2, 2, 1, 384, wbg2 + [[13, 0]]), "parity-check")
    expect_audit_error("cat2_subcol_escape", lambda: verify_witness(bg1, 1, 1, 192, w192, S7_COLS), "subcols")
    bg1_rev = {k: [(-sh) % 384 for sh in v] for k, v in bg1.items()}
    expect_audit_error("cat2_reversed_shift_sign", lambda: verify_witness(bg1_rev, 1, 1, 384, w384), "parity-check")
    expect_audit_error("cat2_punc48_wrong_ls", lambda: verify_witness(bg1, 1, 0, 48, wp48), "parity-check")
    expect_audit_error("cat2_s7_wrong_ls", lambda: verify_witness(bg1, 1, 2, 192, ws7, S7_COLS), "parity-check")

    # --- Category 3: Closed Prover A, Composite & Witness-Only Schema Forgeries (24 controls) ---
    doc_a = copy.deepcopy(results_map["bg1_ls1_Z384_E4"])
    def mut_a(fn):
        d = copy.deepcopy(doc_a)
        fn(d)
        return d

    expect_audit_error("cat3_zero_nodes_step",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][0].update({"nodes": 0, "nodes_per_b0": []})), bg1, bg2, None, verified_d_core_map),
        "positive integer nodes")
    expect_audit_error("cat3_empty_branch_vector",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][0].update({"nodes_per_b0": []})), bg1, bg2, None, verified_d_core_map),
        "nodes_per_b0 length")
    expect_audit_error("cat3_branch_sum_mismatch",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][0].update({"nodes": d["steps"][0]["nodes"] + 1})), bg1, bg2, None, verified_d_core_map),
        "sum(nodes_per_b0)")
    expect_audit_error("cat3_missing_witness_on_sat",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d.update({"witness_core": []})), bg1, bg2, None, verified_d_core_map),
        "non-empty")
    expect_audit_error("cat3_false_syndrome_flag",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["witness_audit"].update({"syn_core_ok": False})), bg1, bg2, None, verified_d_core_map),
        "syn_core_ok")
    expect_audit_error("cat3_fabricated_wt_core",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["witness_audit"].update({"wt_core": 9})), bg1, bg2, None, verified_d_core_map),
        "wt_core")
    expect_audit_error("cat3_fabricated_wt_full",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["witness_audit"].update({"wt_full": 42})), bg1, bg2, None, verified_d_core_map),
        "wt_full")
    expect_audit_error("cat3_manufactured_lb_without_unsat",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: (
            d.update({"search_wmin": 11, "proved_lb": 11, "exact_d": 11}),
            d.__setitem__("steps", [d["steps"][-1]])
        )), bg1, bg2, None, verified_d_core_map), "max UNSAT step")
    expect_audit_error("cat3_forged_exact_mismatch_witness",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d.update({"exact_d": 10})), bg1, bg2, None, verified_d_core_map),
        "exact_d")
    expect_audit_error("cat3_incomplete_unsat_branches",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][0].update({"completed_branches": 25})), bg1, bg2, None, verified_d_core_map),
        "incomplete UNSAT branches")
    expect_audit_error("cat3_missing_completed_branches",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][0].pop("completed_branches")), bg1, bg2, None, verified_d_core_map),
        "invalid step schema")
    expect_audit_error("cat3_zero_node_unsat_branch",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: (
            d["steps"][0]["nodes_per_b0"].__setitem__(0, 2),
            d["steps"][0]["nodes_per_b0"].__setitem__(1, 0),
        )), bg1, bg2, None, verified_d_core_map), "zero-node branch")
    expect_audit_error("cat3_negative_sat_completed_branches",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][-1].update({"completed_branches": -1})), bg1, bg2, None, verified_d_core_map),
        "invalid SAT completed_branches")
    expect_audit_error("cat3_sat_completed_branches_ge_positive_branches",
        lambda: verify_prover_a_receipt("bg1_ls1_Z6_E4", (lambda d: (
            d["steps"][-1].update({"completed_branches": 26}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z6_E4"])), bg1, bg2, None, verified_d_core_map),
        "invalid SAT completed_branches")
    expect_audit_error("cat3_prover_a_float_exact_d",
        lambda: verify_prover_a_receipt("bg1_ls1_Z6_E4", (lambda d: (
            d.update({"exact_d": 2.0}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z6_E4"])), bg1, bg2, None, verified_d_core_map),
        "must be strict int")
    expect_audit_error("cat3_sat_unvisited_witness_branch",
        lambda: verify_prover_a_receipt("bg1_ls1_Z48_puncE4", (lambda d: (
            d["steps"][-1].update({"completed_branches": 0, "nodes_per_b0": [d["steps"][-1]["nodes"]] + [0] * 23}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z48_puncE4"])), bg1, bg2, None, verified_d_core_map),
        "canonical branch index")
    expect_audit_error("cat3_sat_too_many_inflight_branches",
        lambda: verify_prover_a_receipt("bg1_ls1_Z48_puncE4", (lambda d: (
            d["steps"][-1].update({"completed_branches": 0, "nodes": 5, "nodes_per_b0": [1, 1, 1, 1, 1] + [0] * 19}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z48_puncE4"])), bg1, bg2, None, verified_d_core_map),
        "impossible uncompleted visited branches")
    expect_audit_error("cat3_sat_nonprefix_branch_gap",
        lambda: verify_prover_a_receipt("bg1_ls1_Z48_puncE4", (lambda d: (
            d["steps"][-1].update({"completed_branches": 0, "nodes": 2, "nodes_per_b0": [0, 1, 1] + [0] * 21}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z48_puncE4"])), bg1, bg2, None, verified_d_core_map),
        "contiguous prefix")
    expect_audit_error("cat3_sat_missing_canonical_zero_anchor",
        lambda: verify_prover_a_receipt("bg1_ls1_Z48_E4", (lambda d: (
            d.update({"witness_core": [[b, (p + 1) % 48] for b, p in d["witness_core"]]}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z48_E4"])), bg1, bg2, None, verified_d_core_map),
        "canonical position-0 anchor")
    expect_audit_error("cat3_sat_winning_branch_below_min_depth",
        lambda: verify_prover_a_receipt("bg1_ls1_Z48_E4", (lambda d: (
            (lambda st, b0: st.update({"nodes": st["nodes"] - st["nodes_per_b0"][b0] + 1,
                                       "nodes_per_b0": [1 if i == b0 else x for i, x in enumerate(st["nodes_per_b0"])]}))(
                d["steps"][-1], min(b for b, _ in d["witness_core"])), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z48_E4"])), bg1, bg2, None, verified_d_core_map),
        "below minimum feasible depth")
    expect_audit_error("cat3_sat_ext_winning_branch_below_exact_depth",
        lambda: verify_prover_a_receipt("bg2_ls1_Z384_E6", (lambda d: (
            (lambda st, b0: st.update({"nodes": st["nodes"] - st["nodes_per_b0"][b0] + 9,
                                       "nodes_per_b0": [9 if i == b0 else x for i, x in enumerate(st["nodes_per_b0"])]}))(
                d["steps"][-1], min(b for b, _ in d["witness_core"])), d)[1])(
            copy.deepcopy(results_map["bg2_ls1_Z384_E6"])), bg1, bg2, None, verified_d_core_map),
        "below minimum feasible depth")
    expect_audit_error("cat3_prover_a_wmax_exceeds_32",
        lambda: verify_prover_a_receipt("bg1_ls1_Z48_E4", (lambda d: (
            d.update({"search_wmax": 33}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z48_E4"])), bg1, bg2, None, verified_d_core_map),
        "unsupported search range")
    expect_audit_error("cat3_sat_preceding_unsat_step",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: (
            d.update({"search_wmax": 12}),
            d["steps"].append({"w": 12, "found": False, "expected_branches": 26, "completed_branches": 26, "nodes": 26, "elapsed_sec": 0.0, "nodes_per_b0": [1]*26})
        )), bg1, bg2, None, verified_d_core_map), "after SAT step")
    expect_audit_error("cat3_contradictory_search_range",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d.update({"search_wmin": 12, "search_wmax": 4})), bg1, bg2, None, verified_d_core_map),
        "contradictory search range")
    expect_audit_error("cat3_missing_tail_unsat_history",
        lambda: verify_prover_a_receipt("bg2_ls1_Z384_E8", (lambda d: (
            d.update({"search_wmax": 20}),
            d
        )[1])(copy.deepcopy(results_map["bg2_ls1_Z384_E8"])), bg1, bg2, None, verified_d_core_map),
        "missing search history")
    expect_audit_error("cat3_fabricated_high_lb_bg2_e8",
        lambda: verify_prover_a_receipt("bg2_ls1_Z384_E8", (lambda d: (
            d.update({"proved_lb": 26, "search_wmax": 25}),
            d["steps"][-1].update({"w": 25}),
            d
        )[2])(copy.deepcopy(results_map["bg2_ls1_Z384_E8"])), bg1, bg2,
            {"bg": 2, "ls": 1, "Z": 384, "layers": 8, "mode": "unpunc", "subcols": [], "expected_lb": 15, "expected_d_core": 8},
            verified_d_core_map), "non-contiguous")
    expect_audit_error("cat3_exact_d_contradicted_by_higher_lb",
        lambda: verify_prover_a_receipt("bg1_ls1_Z24_E4", (lambda d: (
            d.update({"proved_lb": 100}),
            d
        )[1])(copy.deepcopy(results_map["bg1_ls1_Z24_E4"])), bg1, bg2, None, verified_d_core_map),
        "max UNSAT step")
    expect_audit_error("cat3_witness_only_forged_weights",
        lambda: verify_witness_only_receipt("w", (lambda d: (d.update({"witness_weight": 1, "punc_weight": 1}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z384_E4_punc10_witness"])), bg1, bg2),
        "serialized witness_weight")
    expect_audit_error("cat3_witness_only_extra_d_core_field",
        lambda: verify_witness_only_receipt("w", (lambda d: (d.update({"d_core_assumption": 999}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z384_E4_punc10_witness"])), bg1, bg2),
        "closed witness_only schema")
    expect_audit_error("cat3_witness_only_false_syndrome",
        lambda: verify_witness_only_receipt("w", (lambda d: (d["witness_audit"].update({"syn_core_ok": False}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z384_E4_punc10_witness"])), bg1, bg2),
        "syn_core_ok")
    expect_audit_error("cat3_composite_missing_linked_lb",
        lambda: verify_composite_exact_receipt("c", (lambda d: (d.update({"lower_bound_receipt": "nonexistent.json"}), d)[1])(
            copy.deepcopy(results_map["bg1_ls1_Z192_puncE4_exact9"])), bg1, bg2, results_map),
        "missing")
    expect_audit_error("cat3_empty_steps",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d.update({"steps": []})), bg1, bg2, None, verified_d_core_map),
        "empty/missing steps")
    expect_audit_error("cat3_duplicate_subcols",
        lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d.update({"subcols": [4, 4]})), bg1, bg2, None, verified_d_core_map),
        "duplicate entries in subcols")

    # --- Category 4: Prover B1 LRAT & Prover B2 C11 Forgeries (20 controls) ---
    doc_b1 = copy.deepcopy(results_map["proverB1_lrat_bg1_S7_Z192_W8"])
    def mut_b1(fn):
        d = copy.deepcopy(doc_b1)
        fn(d)
        return d

    expect_audit_error("cat4_lrat_status_failed",
        lambda: verify_prover_b1_lrat_receipt("b1", mut_b1(lambda d: d.update({"status": "FAILED"})), b1_mod, data_dir),
        "LRAT status")
    expect_audit_error("cat4_lrat_duplicate_branch",
        lambda: verify_prover_b1_lrat_receipt("b1", mut_b1(lambda d: d["b0_results"].__setitem__(1, copy.deepcopy(d["b0_results"][0]))), b1_mod, data_dir),
        "duplicate or out-of-order")
    expect_audit_error("cat4_lrat_missing_branch",
        lambda: verify_prover_b1_lrat_receipt("b1", mut_b1(lambda d: d["b0_results"].pop()), b1_mod, data_dir),
        "b0_results count")
    expect_audit_error("cat4_lrat_forged_cnf_dimensions_1344_384",
        lambda: verify_prover_b1_lrat_receipt("b1", mut_b1(lambda d: d["b0_results"][0].update({"nvars": 1344, "nclauses": 384, "lrat_bytes": 10})), b1_mod, data_dir),
        "exact recomputed")
    expect_audit_error("cat4_lrat_forged_cnf_sha256",
        lambda: verify_prover_b1_lrat_receipt("b1", mut_b1(lambda d: d["b0_results"][0].update({"cnf_sha256": "0" * 64})), b1_mod, data_dir),
        "cnf_sha256 mismatch")
    expect_audit_error("cat4_lrat_tiny_proof_bytes",
        lambda: verify_prover_b1_lrat_receipt("b1", mut_b1(lambda d: d["b0_results"][0].update({"lrat_bytes": 5})), b1_mod, data_dir),
        "lrat_bytes")

    def check_prod_b1_parser(rc, out, err):
        if b1_mod.verify_lrat_checker_output(rc, out, err):
            return
        raise AuditError("Production B1 LRAT parser rejected")

    expect_audit_error("cat4_b1_parser_c_not_verified_rc0",
        lambda: check_prod_b1_parser(0, "c NOT VERIFIED\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_b1_parser_s_not_verified_rc0",
        lambda: check_prod_b1_parser(0, "s NOT VERIFIED\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_b1_parser_double_space_contradictory",
        lambda: check_prod_b1_parser(0, "c VERIFIED\nc NOT  VERIFIED\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_b1_parser_mixed_error",
        lambda: check_prod_b1_parser(0, "c ERROR bad hint\nc VERIFIED\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_audit_parser_double_space_contradictory",
        lambda: verify_lrat_checker_output(0, "c VERIFIED\nc NOT  VERIFIED\n", ""), "LRAT proof rejected")
    expect_audit_error("cat4_b1_parser_contradictory_s_satisfiable",
        lambda: check_prod_b1_parser(0, "c VERIFIED\ns SATISFIABLE\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_b1_parser_contradictory_s_unknown",
        lambda: check_prod_b1_parser(0, "c VERIFIED\ns UNKNOWN\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_b1_parser_contradictory_s_rejected",
        lambda: check_prod_b1_parser(0, "c VERIFIED\ns REJECTED\n", ""), "Production B1 LRAT parser rejected")
    expect_audit_error("cat4_audit_parser_contradictory_s_satisfiable",
        lambda: verify_lrat_checker_output(0, "c VERIFIED\ns SATISFIABLE\n", ""), "LRAT proof rejected")

    doc_b2 = copy.deepcopy(results_map["proverB2_c99_bg1_S7_Z192_W13"])
    def mut_b2(fn):
        d = copy.deepcopy(doc_b2)
        fn(d)
        return d

    expect_audit_error("cat4_b2_zero_nodes",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"W": 99, "proved_lb": 100, "total_nodes": 0})), None, verified_d_core_map),
        "total_nodes")
    expect_audit_error("cat4_b2_one_node_across_seven_branches",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"total_nodes": 1, "nodes_per_b0": [1, 0, 0, 0, 0, 0, 0]})), None, verified_d_core_map),
        ">= 1 node")
    expect_audit_error("cat4_b2_inadmissible_d_core_100",
        lambda: verify_prover_b2_receipt("b2_e6", (lambda d: (d.update({"d_core_assumption": 100}), d)[1])(
            copy.deepcopy(results_map["proverB2_c99_bg2_ls1_Z384_E6_W11"])), None, verified_d_core_map),
        "inadmissible d_core_assumption")
    expect_audit_error("cat4_b2_nonzero_d_core_on_e4",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"d_core_assumption": 8})), None, verified_d_core_map),
        "d_core_assumption==0")
    expect_audit_error("cat4_b2_missing_subcols",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.pop("subcols")), None, verified_d_core_map),
        "closed prover_b2_search schema")
    expect_audit_error("cat4_b2_fabricated_witness_and_exact_d",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"exact_d": 14, "witness_core": [[4, 0]]})), None, verified_d_core_map),
        "closed prover_b2_search schema")
    expect_audit_error("cat4_b2_empty_subcols_vs_s7",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"subcols": []})),
                                         {"bg": 1, "ls": 1, "Z": 192, "layers": 4, "W": 13, "subcols": S7_COLS}, verified_d_core_map),
        "incomplete branches")
    expect_audit_error("cat4_b2_found_true_rejected",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"found": True})), None, verified_d_core_map),
        "found=false")
    expect_audit_error("cat4_b2_incomplete_branches",
        lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"completed_branches": 6})), None, verified_d_core_map),
        "incomplete branches")

    # --- Category 5: Data, Duplicate JSON Keys, Inventory, Dual-Compiler ID, Lean Tree, Live B1 & lrat-check ---
    with tempfile.TemporaryDirectory() as td:
        data_copy = os.path.join(td, "data")
        shutil.copytree(data_dir, data_copy)

        def test_bad_data(name, mut_fn, substr):
            dc = os.path.join(td, "d_" + name)
            shutil.copytree(data_copy, dc)
            mut_fn(dc)
            expect_audit_error(name, lambda p=dc: verify_data_dir(p), substr)

        test_bad_data("cat5_bg1_shift_tamper", lambda dc: open(os.path.join(dc, "bg1_ts38212_v1730.csv"), "a").write("0,0,1,1,1,1,1,1,1,1\n"), "SHA-256")
        test_bad_data("cat5_bg2_shift_tamper", lambda dc: open(os.path.join(dc, "bg2_ts38212_v1730.csv"), "a").write("0,0,1,1,1,1,1,1,1,1\n"), "SHA-256")
        test_bad_data("cat5_empty_lifting_sets_sha", lambda dc: open(os.path.join(dc, "lifting_sets_ts38212_v1730.json"), "w").write('{"lifting_sets":{}}'), "SHA-256")
        empty_ls_p = os.path.join(td, "empty_ls.json")
        open(empty_ls_p, "w").write('{"lifting_sets":{}}')
        expect_audit_error("cat5_empty_lifting_sets_structural", lambda: verify_lifting_sets(empty_ls_p), "exact keys 0..7")

        dup_json_p = os.path.join(td, "dup_keys.json")
        open(dup_json_p, "w").write('{"proved_lb": 10, "proved_lb": 11}\n')
        expect_audit_error("cat5_duplicate_json_key", lambda: load_json_strict(dup_json_p), "Duplicate JSON key")

        res_copy = os.path.join(td, "results_missing")
        shutil.copytree(os.path.join(root_dir, "results"), res_copy)
        os.remove(os.path.join(res_copy, "bg2_ls7_Z240_E7.json"))
        expect_audit_error("cat5_missing_required_result_file", lambda: verify_results_bundle(res_copy, data_dir, bg1, bg2, b1_mod), "Missing required Prover A receipt")

        res_copy2 = os.path.join(td, "results_failed_audit_receipt")
        shutil.copytree(os.path.join(root_dir, "results"), res_copy2)
        open(os.path.join(res_copy2, "audit_bad.json"), "w").write('{"status": "FAILED"}\n')
        expect_audit_error("cat5_failed_stored_audit_receipt", lambda: verify_results_bundle(res_copy2, data_dir, bg1, bg2, b1_mod), "non-passing status")

        res_copy3 = os.path.join(td, "results_dual_compiler_node_mismatch")
        shutil.copytree(os.path.join(root_dir, "results"), res_copy3)
        p_llvm = os.path.join(res_copy3, "proverA_llvm23_bg1_ls1_Z384_W10.json")
        d_llvm = json.load(open(p_llvm))
        d_llvm["steps"][0]["nodes"] += 1
        d_llvm["steps"][0]["nodes_per_b0"][0] += 1
        open(p_llvm, "w").write(json.dumps(d_llvm))
        expect_audit_error("cat5_dual_compiler_node_mismatch", lambda: verify_results_bundle(res_copy3, data_dir, bg1, bg2, b1_mod), "Dual-compiler node mismatch")

        res_copy4 = os.path.join(td, "results_dual_compiler_spoofed_id")
        shutil.copytree(os.path.join(root_dir, "results"), res_copy4)
        p_llvm2 = os.path.join(res_copy4, "proverA_llvm23_bg1_ls1_Z384_W10.json")
        d_llvm2 = json.load(open(p_llvm2))
        d_llvm2["compiler"] = "clang-21.0.0 (apple-21000101)"
        open(p_llvm2, "w").write(json.dumps(d_llvm2))
        expect_audit_error("cat5_dual_compiler_spoofed_compiler_id", lambda: verify_results_bundle(res_copy4, data_dir, bg1, bg2, b1_mod), "identical compiler")

        lean_src = os.path.join(root_dir, "lean")
        def make_lean_copy(tag):
            dst = os.path.join(td, "lean_" + tag)
            os.makedirs(os.path.join(dst, "LDPC5G"), exist_ok=True)
            for rel in REQUIRED_LEAN_FILES:
                shutil.copy2(os.path.join(lean_src, rel), os.path.join(dst, rel))
            return dst

        l_del = make_lean_copy("del_wit")
        os.remove(os.path.join(l_del, "LDPC5G/Witnesses.lean"))
        expect_audit_error("cat5_lean_missing_witnesses_file", lambda: verify_lean_tree(l_del), "Missing required Lean artifact")

        l_empty = make_lean_copy("empty_wit")
        open(os.path.join(l_empty, "LDPC5G/Witnesses.lean"), "w").write("-- empty\n")
        expect_audit_error("cat5_lean_empty_witnesses_file", lambda: verify_lean_tree(l_empty), "Missing Lean witness theorem declarations")

        l_comment_ax = make_lean_copy("comment_ax")
        ca_p = os.path.join(l_comment_ax, "CheckAxioms.lean")
        open(ca_p, "w").write("-- " + open(ca_p).read().replace("\n", "\n-- "))
        expect_audit_error("cat5_lean_commented_axiom_directives", lambda: verify_lean_tree(l_comment_ax), "CheckAxioms.lean directives mismatch")

        l_tc = make_lean_copy("wrong_tc")
        open(os.path.join(l_tc, "lean-toolchain"), "w").write("leanprover/lean4:v4.0.0\n")
        expect_audit_error("cat5_lean_wrong_toolchain", lambda: verify_lean_tree(l_tc), "Unexpected lean-toolchain")

        l_pkg = make_lean_copy("bad_pkg")
        lm_p = os.path.join(l_pkg, "lake-manifest.json")
        lm = json.load(open(lm_p))
        lm["name"] = "wrong_package_name"
        open(lm_p, "w").write(json.dumps(lm))
        expect_audit_error("cat5_lean_wrong_package_name", lambda: verify_lean_tree(l_pkg), "lake-manifest package name")

        l_dup = make_lean_copy("dup_manifest")
        tm_p = os.path.join(l_dup, "theorems_manifest.json")
        tm = json.load(open(tm_p))
        tm["core_theorems"][-1] = tm["core_theorems"][0]
        open(tm_p, "w").write(json.dumps(tm))
        expect_audit_error("cat5_lean_duplicate_manifest_theorem", lambda: verify_lean_tree(l_dup), "Duplicate theorem")

        l_trunc = make_lean_copy("trunc_manifest")
        tm_tp = os.path.join(l_trunc, "theorems_manifest.json")
        tm_t = json.load(open(tm_tp))
        tm_t["witness_theorems"][0] = tm_t["witness_theorems"][0][:-1]
        open(tm_tp, "w").write(json.dumps(tm_t))
        expect_audit_error("cat5_lean_truncated_manifest_theorem", lambda: verify_lean_tree(l_trunc), "does not match exact expected")

        l_dupkey = make_lean_copy("dupkey_manifest")
        tm_dk = os.path.join(l_dupkey, "theorems_manifest.json")
        open(tm_dk, "w").write('{"core_theorems": [], "core_theorems": [], "witness_theorems": []}\n')
        expect_audit_error("cat5_lean_manifest_duplicate_json_key", lambda: verify_lean_tree(l_dupkey), "Duplicate JSON key")

        for kw in ("sorry", "admit", "native_decide", "axiom", "Float", "unsafe"):
            lk = make_lean_copy("kw_" + kw)
            open(os.path.join(lk, "LDPC5G/Bad.lean"), "w").write(f"def bad := {kw}\n")
            expect_audit_error(f"cat5_lean_forbidden_{kw}", lambda p=lk: verify_lean_tree(p), "Forbidden Lean token")

        # Prover B1 duplicate --subcols CLI rejection test (always runs, no external solver needed!)
        def run_b1_dup_subcols():
            r = subprocess.run(
                [sys.executable, "-B", b1_path, "--data", data_dir,
                 "--bg", "1", "--ls", "1", "--Z", "3", "--layers", "4", "--W", "1", "--subcols", "4,4"],
                capture_output=True, text=True
            )
            if r.returncode != 0 and "Duplicate subcol" in r.stderr:
                raise AuditError("Prover B1 rejected duplicate subcols")
        expect_audit_error("cat5_b1_reject_duplicate_subcols", run_b1_dup_subcols, "duplicate subcols")

        def run_b1_bool_subcol():
            try:
                b1_mod.run_sat_lrat(data_dir, 1, 1, 3, 4, 1, [True], "cadical", "lrat-check")
            except ValueError as exc:
                if "strict int" in str(exc):
                    raise AuditError("run_sat_lrat rejected bool subcol") from exc
        expect_audit_error("cat5_b1_run_sat_lrat_bool_subcol", run_b1_bool_subcol, "rejected bool subcol")

        def run_b1_empty_iter():
            try:
                b1_mod.run_sat_lrat(data_dir, 1, 1, 3, 4, 2, iter([]), "cadical", "lrat-check")
            except ValueError as exc:
                if "Empty subcols iterable" in str(exc):
                    raise AuditError("run_sat_lrat rejected empty subcols iterator") from exc
        expect_audit_error("cat5_b1_run_sat_lrat_empty_iterator", run_b1_empty_iter, "rejected empty subcols iterator")

        shifts_z3, _, _, core_z3 = b1_mod.load_bg(os.path.join(data_dir, "bg1_ts38212_v1730.csv"), 1, 1, 3)
        def run_b1_wrong_branch_wit():
            try:
                b1_mod.validate_witness_core(shifts_z3, 3, 4, core_z3, list(range(26)), 2, [[4, 0], [7, 1]], expected_b0=0)
            except RuntimeError as exc:
                if "mandatory branch anchor" in str(exc):
                    raise AuditError("B1 rejected wrong-branch SAT witness") from exc
        expect_audit_error("cat5_b1_rejects_wrong_branch_sat_witness", run_b1_wrong_branch_wit, "wrong-branch SAT witness")

        def run_b1_rotated_wit():
            try:
                b1_mod.validate_witness_core(shifts_z3, 3, 4, core_z3, list(range(4, 26)), 2, [[4, 1], [7, 2]], expected_b0=4)
            except RuntimeError as exc:
                if "mandatory branch anchor" in str(exc):
                    raise AuditError("B1 rejected rotated SAT witness") from exc
        expect_audit_error("cat5_b1_rejects_rotated_sat_witness", run_b1_rotated_wit, "rotated SAT witness")

        def run_b1_bad_param(bg_v, z_v, lay_v, tag_s):
            try:
                b1_mod.run_sat_lrat(data_dir, bg_v, 1, z_v, lay_v, 1, [0], "cadical", "lrat-check")
            except ValueError as exc:
                if "Invalid" in str(exc):
                    raise AuditError(f"B1 rejected {tag_s}") from exc
        expect_audit_error("cat5_b1_run_sat_lrat_bg1_layer_47", lambda: run_b1_bad_param(1, 3, 47, "BG1 layer 47"), "BG1 layer 47")
        expect_audit_error("cat5_b1_run_sat_lrat_bg2_layer_43", lambda: run_b1_bad_param(2, 3, 43, "BG2 layer 43"), "BG2 layer 43")
        expect_audit_error("cat5_b1_run_sat_lrat_Z_385", lambda: run_b1_bad_param(1, 385, 4, "Z 385"), "Z 385")

        def run_cli_neg(flag_name):
            r = subprocess.run(
                [sys.executable, "-B", os.path.abspath(__file__), "--root", root_dir, flag_name, "-1"],
                capture_output=True, text=True
            )
            if r.returncode != 0 and "must be >= 0" in (r.stdout + r.stderr):
                raise AuditError(f"CLI rejected negative {flag_name}")
        expect_audit_error("cat5_cli_negative_replay_max_nodes", lambda: run_cli_neg("--replay-max-nodes"), "rejected negative")
        expect_audit_error("cat5_cli_negative_replay_lrat_max_Z", lambda: run_cli_neg("--replay-lrat-max-Z"), "rejected negative")

        # Nested witness_audit, UNSAT placeholder, typed provenance, timings, NaN JSON, audit reconciliation
        expect_audit_error("cat5_witness_audit_missing_field",
            lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["witness_audit"].pop("punc_e8")), bg1, bg2, None, verified_d_core_map),
            "closed witness_audit schema")
        expect_audit_error("cat5_witness_audit_unexpected_field",
            lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["witness_audit"].update({"bogus": 0})), bg1, bg2, None, verified_d_core_map),
            "closed witness_audit schema")
        expect_audit_error("cat5_unsat_fabricated_witness_audit",
            lambda: verify_prover_a_receipt("bg2_ls1_Z384_E8", (lambda d: (
                d["witness_audit"].update({"syn_core_ok": True, "wt_core": 8}), d)[1])(
                copy.deepcopy(results_map["bg2_ls1_Z384_E8"])), bg1, bg2, None, verified_d_core_map),
            "syn_core_ok must be false")
        expect_audit_error("cat5_prover_a_negative_elapsed_sec",
            lambda: verify_prover_a_receipt("forged", mut_a(lambda d: d["steps"][0].update({"elapsed_sec": -0.1})), bg1, bg2, None, verified_d_core_map),
            "elapsed_sec must be finite nonnegative")
        expect_audit_error("cat5_b2_null_compiler",
            lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"compiler": None})), None, verified_d_core_map),
            "invalid B2 compiler")
        expect_audit_error("cat5_b2_nonstring_prover",
            lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"prover": 123})), None, verified_d_core_map),
            "invalid B2 prover")
        expect_audit_error("cat5_b2_negative_elapsed_sec",
            lambda: verify_prover_b2_receipt("b2", mut_b2(lambda d: d.update({"elapsed_sec": -1.0})), None, verified_d_core_map),
            "elapsed_sec must be finite nonnegative")

        nan_json_p = os.path.join(td, "nan.json")
        open(nan_json_p, "w").write('{"elapsed_sec": NaN}\n')
        expect_audit_error("cat5_nonstandard_json_nan", lambda: load_json_strict(nan_json_p), "Nonstandard JSON constant")

        res_copy_aud = os.path.join(td, "results_inconsistent_audit_summary")
        shutil.copytree(os.path.join(root_dir, "results"), res_copy_aud)
        def make_valid_audit_summary():
            return {
                "tables_verified": {"bg1_nnz": 316, "bg2_nnz": 197, "lifting_sizes": 51, "puncturing_injective_lifts": 102},
                "macwilliams_z3": {"C_E4_3": [0, 9, 24, 738, 5673, 74909], "C_E6_3": [0, 9, 6, 297, 1317, 21895], "Cp_E4_3": [0, 45, 968, 15852, 218232, 2442557]},
                "prover_a_search_receipts": 89, "composite_exact_receipts": 1, "witness_only_receipts": 4,
                "witnesses_verified": 70, "dual_compiler_matches": 4, "lrat_suites_metadata_checked": 12,
                "lrat_branches_cnf_recomputed": 178, "b2_metadata_checked": 41, "lean_declared_theorems": 72,
                "lean_distinct_witness_pairs": 58,
                "tamper_controls_rejected": TAMPER_BASE_COUNT + TAMPER_LRAT_DELTA + TAMPER_CADICAL_DELTA,
                "tamper_controls_total": TAMPER_BASE_COUNT + TAMPER_LRAT_DELTA + TAMPER_CADICAL_DELTA,
                "live_native_replayed_a": 0, "live_native_replayed_b2": 0,
                "live_lrat_replayed_suites": 0, "live_lrat_replayed_branches": 0,
                "replay_config": {
                    "replay_native": False, "replay_max_nodes": 50000000,
                    "replay_lrat": False, "replay_lrat_max_Z": 96,
                    "lrat_check_enabled": True, "cadical_enabled": True,
                },
                "python_debug_flag": False, "status": "ALL_CHECKS_PASSED",
            }

        def test_bad_stored_audit(tag, mut_fn, substr):
            rc_dir = os.path.join(td, "res_" + tag)
            shutil.copytree(os.path.join(root_dir, "results"), rc_dir)
            for af in glob.glob(os.path.join(rc_dir, "audit_*.json")):
                os.remove(af)
            doc_a = make_valid_audit_summary()
            mut_fn(doc_a)
            open(os.path.join(rc_dir, "audit_test.json"), "w").write(json.dumps(doc_a))
            expect_audit_error(tag, lambda d=rc_dir: verify_results_bundle(d, data_dir, bg1, bg2, b1_mod), substr)

        test_bad_stored_audit("cat5_inconsistent_stored_audit_summary",
            lambda d: d.update({"prover_a_search_receipts": 999}), "must be strict int 89")
        test_bad_stored_audit("cat5_audit_impossible_native_replay_a",
            lambda d: (d["replay_config"].update({"replay_native": True, "replay_max_nodes": 0}), d.update({"live_native_replayed_a": 999})),
            "exceeds eligible")
        test_bad_stored_audit("cat5_audit_impossible_native_replay_b2",
            lambda d: (d["replay_config"].update({"replay_native": True, "replay_max_nodes": 0}), d.update({"live_native_replayed_b2": 42})),
            "exceeds eligible")
        test_bad_stored_audit("cat5_audit_impossible_lrat_branch_combo",
            lambda d: d.update({"live_lrat_replayed_suites": 0, "live_lrat_replayed_branches": 179}),
            "impossible live LRAT")
        test_bad_stored_audit("cat5_audit_impossible_tamper_total",
            lambda d: d.update({"tamper_controls_rejected": 999, "tamper_controls_total": 999}),
            "invalid tamper control counts")
        test_bad_stored_audit("cat5_audit_bool_composite_count",
            lambda d: d.update({"composite_exact_receipts": True}), "must be strict int 1")
        test_bad_stored_audit("cat5_audit_float_prover_a_count",
            lambda d: d.update({"prover_a_search_receipts": 89.0}), "must be strict int 89")
        test_bad_stored_audit("cat5_audit_bool_macwilliams_coeff",
            lambda d: d["macwilliams_z3"]["C_E4_3"].__setitem__(0, False), "strict-int mismatch")
        test_bad_stored_audit("cat5_audit_replay_lrat_without_both_tools",
            lambda d: (d["replay_config"].update({"replay_lrat": True, "replay_lrat_max_Z": 96, "lrat_check_enabled": False, "cadical_enabled": False}),
                       d.update({"live_lrat_replayed_suites": 3, "live_lrat_replayed_branches": 59,
                                 "tamper_controls_rejected": TAMPER_BASE_COUNT, "tamper_controls_total": TAMPER_BASE_COUNT})),
            "without both lrat_check_enabled and cadical_enabled")
        test_bad_stored_audit("cat5_audit_replay_lrat_without_cadical",
            lambda d: (d["replay_config"].update({"replay_lrat": True, "replay_lrat_max_Z": 96, "lrat_check_enabled": True, "cadical_enabled": False}),
                       d.update({"live_lrat_replayed_suites": 3, "live_lrat_replayed_branches": 59,
                                 "tamper_controls_rejected": TAMPER_BASE_COUNT + TAMPER_LRAT_DELTA,
                                 "tamper_controls_total": TAMPER_BASE_COUNT + TAMPER_LRAT_DELTA})),
            "without both lrat_check_enabled and cadical_enabled")
        test_bad_stored_audit("cat5_audit_replay_lrat_without_lrat_check",
            lambda d: (d["replay_config"].update({"replay_lrat": True, "replay_lrat_max_Z": 96, "lrat_check_enabled": False, "cadical_enabled": True}),
                       d.update({"live_lrat_replayed_suites": 3, "live_lrat_replayed_branches": 59,
                                 "tamper_controls_rejected": TAMPER_BASE_COUNT, "tamper_controls_total": TAMPER_BASE_COUNT})),
            "without both lrat_check_enabled and cadical_enabled")

        # Shared max-weight UNSAT selection control: inflate earlier UNSAT step > 50M while leaving final UNSAT step <= 50M
        rc_sel = os.path.join(td, "res_max_weight_selection")
        shutil.copytree(os.path.join(root_dir, "results"), rc_sel)
        for af in glob.glob(os.path.join(rc_sel, "audit_*.json")):
            os.remove(af)
        p_z48 = os.path.join(rc_sel, "bg1_ls1_Z48_E4.json")
        d_z48 = json.load(open(p_z48))
        d_z48["steps"][0]["nodes"] = 60000000
        d_z48["steps"][0]["nodes_per_b0"][0] = 60000000 - 25
        open(p_z48, "w").write(json.dumps(d_z48))
        aud_49 = make_valid_audit_summary()
        aud_49["replay_config"].update({"replay_native": True, "replay_max_nodes": 50000000})
        aud_49.update({"live_native_replayed_a": 49, "live_native_replayed_b2": 24})
        open(os.path.join(rc_sel, "audit_test.json"), "w").write(json.dumps(aud_49))
        expect_audit_error("cat5_audit_replay_selection_uses_max_weight_step",
            lambda: verify_results_bundle(rc_sel, data_dir, bg1, bg2, b1_mod),
            "native replay counts (49,24) != eligible (50,24)")

        # Composite wrong-instance same-distance substitution control (BG1 ls=3 Z=224 d=9 substituted for punc Z=192 d=9)
        res_comp_sub = os.path.join(td, "res_comp_wrong_inst")
        shutil.copytree(os.path.join(root_dir, "results"), res_comp_sub)
        d_ls3 = copy.deepcopy(results_map["bg1_ls3_Z224_E4"])
        fake_comp = {
            "receipt_type": "composite_exact",
            "bg": 1, "mode": "unpunc", "layers": 4, "ls": 3, "Z": 224, "subcols": [],
            "lower_bound_receipt": "bg1_ls3_Z224_E4.json",
            "proved_lb": 9, "witness_weight": 9, "punc_weight": 9, "exact_d": 9,
            "witness_source": "substituted instance",
            "witness_core": d_ls3["witness_core"],
            "witness_audit": d_ls3["witness_audit"],
        }
        open(os.path.join(res_comp_sub, "bg1_ls1_Z192_puncE4_exact9.json"), "w").write(json.dumps(fake_comp))
        expect_audit_error("cat5_composite_wrong_instance_same_distance",
            lambda: verify_results_bundle(res_comp_sub, data_dir, bg1, bg2, b1_mod),
            "composite ls=3 != expected 1")

        # Lean witness pair recomputation tamper control (rotate Z=320 duplicate witness -> 59 distinct pairs)
        l_rot = make_lean_copy("rot_witness_pair")
        wp = os.path.join(l_rot, "LDPC5G/Witnesses.lean")
        wtxt = open(wp).read()
        target_sup = "def supp_bg2_ls2_Z320_puncE4_exact : List (Nat × Nat) :=\n  [(5, 0), (5, 263), (7, 0), (7, 174), (12, 174), (12, 263), (13, 174), (13, 263)]"
        shifted_sup = "def supp_bg2_ls2_Z320_puncE4_exact : List (Nat × Nat) :=\n  [(5, 1), (5, 264), (7, 1), (7, 175), (12, 175), (12, 264), (13, 175), (13, 264)]"
        require(target_sup in wtxt, "Internal test anchor missing in Witnesses.lean")
        open(wp, "w").write(wtxt.replace(target_sup, shifted_sup, 1))
        expect_audit_error("cat5_lean_rotated_duplicate_witness_pair", lambda: verify_lean_tree(l_rot, bg1, bg2), "Recomputed distinct Lean witness pairs=59")

        l_alias = make_lean_copy("alias_matrix_tbl")
        wp_a = os.path.join(l_alias, "LDPC5G/Witnesses.lean")
        wtxt_a = open(wp_a).read()
        # Duplicate tbl_bg2_ls4_E4 under a new identifier and point bg2_ls4_Z288_puncE4_exact to the alias + same support -> true distinct pairs = 57
        m_tbl4 = re.search(r"(def tbl_bg2_ls4_E4 : Fin 4 → List \(Nat × Nat\).*?\| ⟨3, _⟩ => \[[^\]]*\])", wtxt_a, flags=re.S)
        require(m_tbl4 is not None, "Internal anchor tbl_bg2_ls4_E4 not found")
        alias_def = m_tbl4.group(1).replace("def tbl_bg2_ls4_E4", "def tbl_bg2_ls4_E4_alias", 1)
        wtxt_a = wtxt_a.replace(m_tbl4.group(1), m_tbl4.group(1) + "\n\n" + alias_def, 1)
        old_thm4 = (
            "theorem bg2_ls4_Z288_puncE4_exact :\n"
            "    let H := qcFromTable (m := 4) (n := 14) (Z := 288) tbl_bg2_ls4_E4\n"
            "    let c := ofSupport 14 288 supp_bg2_ls4_Z288_puncE4_exact\n"
            "    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by\n"
            "  refine ⟨sparse_check_sound tbl_bg2_ls4_E4 (by decide) supp_bg2_ls4_Z288_puncE4_exact (by decide) (by decide),\n"
            "          ?_, ?_⟩\n"
            "  · exact (hammingWeight_ofSupport (n := 14) (Z := 288) supp_bg2_ls4_Z288_puncE4_exact (by decide)).trans rfl\n"
            "  · exact (puncWeight_ofSupport (n := 14) (Z := 288) supp_bg2_ls4_Z288_puncE4_exact (by decide)).trans rfl"
        )
        new_thm4 = old_thm4.replace("tbl_bg2_ls4_E4", "tbl_bg2_ls4_E4_alias").replace("supp_bg2_ls4_Z288_puncE4_exact", "supp_bg2_ls4_Z288_E4_exact")
        require(old_thm4 in wtxt_a, "Internal anchor old_thm4 not found")
        wtxt_a = wtxt_a.replace(old_thm4, new_thm4, 1)
        open(wp_a, "w").write(wtxt_a)
        expect_audit_error("cat5_lean_aliased_duplicate_matrix_table", lambda: verify_lean_tree(l_alias, bg1, bg2), "Recomputed distinct Lean witness pairs=57")

        l_shad = make_lean_copy("shadowed_dup_col")
        wp_s = os.path.join(l_shad, "LDPC5G/Witnesses.lean")
        wtxt_s = open(wp_s).read()
        m_tbl5 = re.search(r"(def tbl_bg2_ls5_E4 : Fin 4 → List \(Nat × Nat\).*?\| ⟨3, _⟩ => \[[^\]]*\])", wtxt_s, flags=re.S)
        require(m_tbl5 is not None, "Internal anchor tbl_bg2_ls5_E4 not found")
        shad_def = m_tbl5.group(1).replace("def tbl_bg2_ls5_E4", "def tbl_bg2_ls5_E4_shadow", 1).replace("(0, 156)", "(0, 156), (0, 99)", 1)
        wtxt_s = wtxt_s.replace(m_tbl5.group(1), m_tbl5.group(1) + "\n\n" + shad_def, 1)
        wtxt_s = wtxt_s.replace(
            "theorem bg2_ls5_Z352_puncE4_exact :\n    let H := qcFromTable (m := 4) (n := 14) (Z := 352) tbl_bg2_ls5_E4\n    let c := ofSupport 14 352 supp_bg2_ls5_Z352_puncE4_exact",
            "theorem bg2_ls5_Z352_puncE4_exact :\n    let H := qcFromTable (m := 4) (n := 14) (Z := 352) tbl_bg2_ls5_E4_shadow\n    let c := ofSupport 14 352 supp_bg2_ls5_Z352_E4_exact",
            1,
        )
        open(wp_s, "w").write(wtxt_s)
        expect_audit_error("cat5_lean_shadowed_duplicate_column_alias", lambda: verify_lean_tree(l_shad, bg1, bg2), "Duplicate shadowed column")

        l_badsh = make_lean_copy("noncanonical_altered_shift")
        wp_b = os.path.join(l_badsh, "LDPC5G/Witnesses.lean")
        wtxt_b = open(wp_b).read()
        bad_def = m_tbl5.group(1).replace("def tbl_bg2_ls5_E4", "def tbl_custom_altered", 1).replace("(0, 156)", "(0, 157)", 1)
        wtxt_b = wtxt_b.replace(m_tbl5.group(1), m_tbl5.group(1) + "\n\n" + bad_def, 1)
        old_thm5 = (
            "theorem bg2_ls5_Z352_puncE4_exact :\n"
            "    let H := qcFromTable (m := 4) (n := 14) (Z := 352) tbl_bg2_ls5_E4\n"
            "    let c := ofSupport 14 352 supp_bg2_ls5_Z352_puncE4_exact\n"
            "    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by\n"
            "  refine ⟨sparse_check_sound tbl_bg2_ls5_E4 (by decide) supp_bg2_ls5_Z352_puncE4_exact (by decide) (by decide),"
        )
        new_thm5 = old_thm5.replace("tbl_bg2_ls5_E4", "tbl_custom_altered")
        require(old_thm5 in wtxt_b, "Internal anchor old_thm5 not found")
        wtxt_b = wtxt_b.replace(old_thm5, new_thm5, 1)
        open(wp_b, "w").write(wtxt_b)
        expect_audit_error("cat5_lean_noncanonical_alias_altered_shift", lambda: verify_lean_tree(l_badsh, bg1, bg2), "differs from canonical ETSI")

        l_ctor = make_lean_copy("constructor_angle_bracket")
        wp_c = os.path.join(l_ctor, "LDPC5G/Witnesses.lean")
        wtxt_c = open(wp_c).read()
        require("(0, 307)" in wtxt_c, "Internal anchor (0, 307) not found")
        open(wp_c, "w").write(wtxt_c.replace("(0, 307)", "⟨0, 308⟩, (0, 307)", 1))
        expect_audit_error("cat5_lean_constructor_angle_bracket_entry", lambda: verify_lean_tree(l_ctor, bg1, bg2), "Unsupported Lean list syntax")

        l_ann = make_lean_copy("type_annotated_entry")
        wp_an = os.path.join(l_ann, "LDPC5G/Witnesses.lean")
        wtxt_an = open(wp_an).read()
        open(wp_an, "w").write(wtxt_an.replace("(0, 307)", "(0, 307 : Nat × Nat)", 1))
        expect_audit_error("cat5_lean_type_annotated_table_entry", lambda: verify_lean_tree(l_ann, bg1, bg2), "Unsupported Lean list syntax")

        l_map = make_lean_copy("support_map_rotation")
        wp_m = os.path.join(l_map, "LDPC5G/Witnesses.lean")
        wtxt_m = open(wp_m).read()
        old_s320 = "def supp_bg2_ls2_Z320_puncE4_exact : List (Nat × Nat) :=\n  [(5, 0), (5, 263), (7, 0), (7, 174), (12, 174), (12, 263), (13, 174), (13, 263)]"
        new_s320 = old_s320 + ".map (fun x => (x.1, (x.2 + 1) % 320))"
        require(old_s320 in wtxt_m, "Internal anchor supp_bg2_ls2_Z320_puncE4_exact not found")
        open(wp_m, "w").write(wtxt_m.replace(old_s320, new_s320, 1))
        expect_audit_error("cat5_lean_support_map_rotation", lambda: verify_lean_tree(l_map, bg1, bg2), "Unsupported Lean support expression")

        l_oob = make_lean_copy("support_oob_pos")
        wp_o = os.path.join(l_oob, "LDPC5G/Witnesses.lean")
        wtxt_o = open(wp_o).read()
        old_s384 = "def supp_bg1_ls1_Z384_E4_wt11 : List (Nat × Nat) :=\n  [(5, 0),"
        require(old_s384 in wtxt_o, "Internal anchor supp_bg1_ls1_Z384_E4_wt11 not found")
        open(wp_o, "w").write(wtxt_o.replace(old_s384, "def supp_bg1_ls1_Z384_E4_wt11 : List (Nat × Nat) :=\n  [(5, 384),", 1))
        expect_audit_error("cat5_lean_support_oob_position_Z", lambda: verify_lean_tree(l_oob, bg1, bg2), "Out-of-range coordinate")

        l_rfl = make_lean_copy("reflexive_conclusion")
        wp_r = os.path.join(l_rfl, "LDPC5G/Witnesses.lean")
        wtxt_r = open(wp_r).read()
        old_cl = "IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 11 := by"
        require(old_cl in wtxt_r, "Internal anchor theorem conclusion not found")
        open(wp_r, "w").write(wtxt_r.replace(old_cl, "0 = 0 := by -- replaced", 1))
        expect_audit_error("cat5_lean_reflexive_theorem_conclusion", lambda: verify_lean_tree(l_rfl, bg1, bg2), "mismatch manifest")

        l_taut = make_lean_copy("structural_tautology")
        tp_th = os.path.join(l_taut, "LDPC5G/Theorems.lean")
        th_txt = open(tp_th).read()
        m_wlog = re.search(r"theorem wlog_canonical_representative\b.*?(?=\n(?:/--|theorem\b|def\b|end\b))", th_txt, flags=re.S)
        require(m_wlog is not None, "Internal anchor wlog_canonical_representative not found")
        open(tp_th, "w").write(th_txt.replace(m_wlog.group(0), "theorem wlog_canonical_representative : 0 = 0 := by\n  rfl", 1))
        expect_audit_error("cat5_lean_structural_theorem_tautology", lambda: verify_lean_tree(l_taut, bg1, bg2), "Structural Lean proposition mismatch")

        l_extra = make_lean_copy("witnesses_extra_decl")
        wp_ex = os.path.join(l_extra, "LDPC5G/Witnesses.lean")
        ex_orig = open(wp_ex).read()
        open(wp_ex, "w").write(ex_orig + "\ndef stray_extra_def : Nat := 0\n")
        expect_audit_error("cat5_lean_witnesses_trailing_tactic_or_extra_decl", lambda: verify_lean_tree(l_extra, bg1, bg2), "Unconsumed syntax")

        l_noimp = make_lean_copy("missing_witnesses_import")
        rm_p = os.path.join(l_noimp, "LDPC5G.lean")
        rm_orig = open(rm_p).read()
        open(rm_p, "w").write(rm_orig.replace("public import LDPC5G.Witnesses", "-- removed", 1))
        expect_audit_error("cat5_lean_missing_witnesses_import_in_root", lambda: verify_lean_tree(l_noimp, bg1, bg2), "missing required import LDPC5G.Witnesses")

        def make_fake_root(tag):
            fr = os.path.join(td, "root_" + tag)
            os.makedirs(os.path.join(fr, "verify_receipts/lean"), exist_ok=True)
            shutil.copytree(data_dir, os.path.join(fr, "data"))
            shutil.copytree(os.path.join(root_dir, "results"), os.path.join(fr, "results"))
            fl = os.path.join(fr, "lean")
            os.makedirs(os.path.join(fl, "LDPC5G"), exist_ok=True)
            for rel in REQUIRED_LEAN_FILES + ["generate_witnesses.py"]:
                shutil.copy2(os.path.join(lean_src, rel), os.path.join(fl, rel))
            vr_src = os.path.join(root_dir, "verify_receipts/lean")
            for fn_vr in ("lake_build.log", "axioms.log", "leanchecker_fresh.log", "nanoda.log", "con_ron.log"):
                if os.path.isfile(os.path.join(vr_src, fn_vr)):
                    shutil.copy2(os.path.join(vr_src, fn_vr), os.path.join(fr, "verify_receipts/lean", fn_vr))
            return fr, fl

        fr_stale, fl_stale = make_fake_root("stale_lean_digest")
        open(os.path.join(fr_stale, "verify_receipts/lean/leanchecker_fresh.log"), "w").write(
            f"replaying LDPC5G with --fresh\nLEANCHECKER_FRESH_PASS: exit_code=0 toolchain={EXPECTED_TOOLCHAIN} sources_sha256={'0' * 64}\nLEANEXPORT_NDJSON_SHA256: {EXPECTED_NDJSON_SHA256}\n"
        )
        expect_audit_error("cat5_lean_stale_sources_digest", lambda: verify_lean_tree(fl_stale, bg1, bg2, root_dir=fr_stale), "Stale Lean source digest")

        fr_miss, fl_miss = make_fake_root("missing_kernel_receipt")
        os.remove(os.path.join(fr_miss, "verify_receipts/lean/leanchecker_fresh.log"))
        expect_audit_error("cat5_lean_missing_kernel_receipt", lambda: verify_lean_tree(fl_miss, bg1, bg2, root_dir=fr_miss), "Missing required Lean kernel receipt")

        fr_contra, fl_contra = make_fake_root("contradictory_kernel_receipt")
        lc_cp = os.path.join(fr_contra, "verify_receipts/lean/leanchecker_fresh.log")
        lc_orig = open(lc_cp).read()
        open(lc_cp, "w").write(lc_orig + f"LEANCHECKER_FRESH_PASS: exit_code=1 toolchain={EXPECTED_TOOLCHAIN} sources_sha256={'0' * 64}\n")
        expect_audit_error("cat5_lean_contradictory_kernel_receipt", lambda: verify_lean_tree(fl_contra, bg1, bg2, root_dir=fr_contra), "Unrecognized or contradictory record")

        fr_dupv, fl_dupv = make_fake_root("duplicate_kernel_verdict")
        lc_dp = os.path.join(fr_dupv, "verify_receipts/lean/leanchecker_fresh.log")
        lc_dlines = [ln for ln in open(lc_dp).read().splitlines() if ln.strip()]
        pass_ln = next(ln for ln in lc_dlines if ln.startswith("LEANCHECKER_FRESH_PASS:"))
        open(lc_dp, "w").write("\n".join(lc_dlines + [pass_ln]) + "\n")
        expect_audit_error("cat5_lean_duplicate_kernel_receipt_verdict", lambda: verify_lean_tree(fl_dupv, bg1, bg2, root_dir=fr_dupv), "Expected exactly 1 affirmative")

        fr_dupax, fl_dupax = make_fake_root("duplicate_axiom_report")
        ax_dp = os.path.join(fr_dupax, "verify_receipts/lean/axioms.log")
        ax_orig = open(ax_dp).read()
        open(ax_dp, "w").write("'LDPC5G.sparse_check_sound' depends on axioms: [propext]\n" + ax_orig)
        expect_audit_error("cat5_lean_duplicate_axiom_report_in_receipt", lambda: verify_lean_tree(fl_dupax, bg1, bg2, root_dir=fr_dupax), "Duplicate axiom report")

        l_ext_c = make_lean_copy("extra_structural_thm")
        tp_ec = os.path.join(l_ext_c, "LDPC5G/Theorems.lean")
        ec_orig = open(tp_ec).read()
        open(tp_ec, "w").write(ec_orig + "\ntheorem stray_core_theorem : 0 = 0 := by rfl\n")
        expect_audit_error("cat5_lean_extra_structural_theorem", lambda: verify_lean_tree(l_ext_c, bg1, bg2), "Unexpected extra Lean core theorem")

        l_dup_c = make_lean_copy("dup_structural_thm")
        tp_dc = os.path.join(l_dup_c, "LDPC5G/Theorems.lean")
        dc_orig = open(tp_dc).read()
        open(tp_dc, "w").write(dc_orig + "\ntheorem cyclic_shift_codeword : 0 = 0 := by rfl\n")
        expect_audit_error("cat5_lean_duplicate_structural_theorem", lambda: verify_lean_tree(l_dup_c, bg1, bg2), "Duplicate structural Lean theorem")

        # Strict axiom-grammar, live verify_lean.sh gate, export-digest, external-kernel receipt & structural-syntax tamper controls
        fr_ax_emp, fl_ax_emp = make_fake_root("ax_empty_elems")
        ax_ep = os.path.join(fr_ax_emp, "verify_receipts/lean/axioms.log")
        ax_e_lines = open(ax_ep).read().splitlines()
        ax_e_lines[0] = "'LDPC5G.sparse_check_sound' depends on axioms: [,,]"
        open(ax_ep, "w").write("\n".join(ax_e_lines) + "\n")
        expect_audit_error("cat5_lean_axioms_empty_elements", lambda: verify_lean_tree(fl_ax_emp, bg1, bg2, root_dir=fr_ax_emp), "Malformed or unrecognized line")

        fr_ax_rep, fl_ax_rep = make_fake_root("ax_repeated_entry")
        ax_rp = os.path.join(fr_ax_rep, "verify_receipts/lean/axioms.log")
        ax_r_lines = open(ax_rp).read().splitlines()
        ax_r_lines[0] = "'LDPC5G.sparse_check_sound' depends on axioms: [propext, propext]"
        open(ax_rp, "w").write("\n".join(ax_r_lines) + "\n")
        expect_audit_error("cat5_lean_axioms_repeated_entry", lambda: verify_lean_tree(fl_ax_rep, bg1, bg2, root_dir=fr_ax_rep), "Repeated axiom entry")

        fr_ax_delim, fl_ax_delim = make_fake_root("ax_malformed_delim")
        ax_dlp = os.path.join(fr_ax_delim, "verify_receipts/lean/axioms.log")
        ax_dl_lines = open(ax_dlp).read().splitlines()
        ax_dl_lines[0] = "'LDPC5G.sparse_check_sound' depends on axioms: [propext,]"
        open(ax_dlp, "w").write("\n".join(ax_dl_lines) + "\n")
        expect_audit_error("cat5_lean_axioms_malformed_delimiter", lambda: verify_lean_tree(fl_ax_delim, bg1, bg2, root_dir=fr_ax_delim), "Malformed or unrecognized line")

        def run_live_verify_lean_sh_gate():
            sh_txt = open(os.path.join(lean_src, "verify_lean.sh")).read()
            m_g = re.search(r"""python3 -O -B - "\$OUT/axioms\.log" "\$ROOT/theorems_manifest\.json" << 'PY'\n(.*?)\nPY""", sh_txt, flags=re.S)
            require(m_g is not None, "Could not locate embedded axiom gate in lean/verify_lean.sh")
            gate_src = m_g.group(1)
            ok_log = os.path.join(root_dir, "verify_receipts/lean/axioms.log")
            man_p = os.path.join(lean_src, "theorems_manifest.json")
            r_ok = subprocess.run([sys.executable, "-O", "-B", "-c", gate_src, ok_log, man_p], capture_output=True, text=True)
            require(r_ok.returncode == 0 and "AXIOM_GATE_PASS:" in r_ok.stdout, f"Live verify_lean.sh axiom gate positive control failed: {r_ok.stderr}")
            orig_lns = open(ok_log).read().splitlines()
            bad_cases = [
                ("unrecognized", "\n".join(orig_lns + ["error: unexpected diagnostic"]) + "\n"),
                ("empty_elems", "\n".join(["'LDPC5G.sparse_check_sound' depends on axioms: [,,]"] + orig_lns[1:]) + "\n"),
                ("repeated_ax", "\n".join(["'LDPC5G.sparse_check_sound' depends on axioms: [propext, propext]"] + orig_lns[1:]) + "\n"),
                ("sorry_trailing", "\n".join(orig_lns + ["'LDPC5G.sparse_check_sound' depends on axioms: [sorryAx] trailing"]) + "\n"),
                ("dup_theorem", "\n".join(["'LDPC5G.sparse_check_sound' depends on axioms: [propext]"] + orig_lns) + "\n"),
            ]
            for tag_b, payload_b in bad_cases:
                bp = os.path.join(td, f"sh_ax_{tag_b}.log")
                open(bp, "w").write(payload_b)
                r_b = subprocess.run([sys.executable, "-O", "-B", "-c", gate_src, bp, man_p], capture_output=True, text=True)
                require(r_b.returncode != 0 and "AXIOM_GATE_FAIL:" in (r_b.stdout + r_b.stderr),
                        f"Live verify_lean.sh axiom gate unexpectedly accepted {tag_b}")
            raise AuditError("Live verify_lean.sh axiom gate rejected all 5 malformed/extra/duplicate cases")
        expect_audit_error("cat5_lean_verify_sh_axiom_gate_rejects_malformed_and_extra", run_live_verify_lean_sh_gate, "rejected all 5")

        fr_noexp, fl_noexp = make_fake_root("missing_export_digest")
        lc_np = os.path.join(fr_noexp, "verify_receipts/lean/leanchecker_fresh.log")
        lc_np_orig = open(lc_np).read()
        open(lc_np, "w").write("\n".join(ln for ln in lc_np_orig.splitlines() if not ln.startswith("LEANEXPORT_NDJSON_SHA256:")) + "\n")
        expect_audit_error("cat5_lean_missing_export_digest", lambda: verify_lean_tree(fl_noexp, bg1, bg2, root_dir=fr_noexp), "Expected exactly 1 LEANEXPORT_NDJSON_SHA256")

        fr_badexp, fl_badexp = make_fake_root("wrong_export_digest")
        lc_bp = os.path.join(fr_badexp, "verify_receipts/lean/leanchecker_fresh.log")
        lc_bp_orig = open(lc_bp).read()
        open(lc_bp, "w").write(re.sub(r"LEANEXPORT_NDJSON_SHA256: [0-9a-f]{64}", f"LEANEXPORT_NDJSON_SHA256: {'f' * 64}", lc_bp_orig))
        expect_audit_error("cat5_lean_wrong_export_digest", lambda: verify_lean_tree(fl_badexp, bg1, bg2, root_dir=fr_badexp), "Unexpected LEANEXPORT_NDJSON_SHA256")

        fr_miss_nan, fl_miss_nan = make_fake_root("missing_nanoda_log")
        os.remove(os.path.join(fr_miss_nan, "verify_receipts/lean/nanoda.log"))
        expect_audit_error("cat5_lean_missing_external_kernel_receipt", lambda: verify_lean_tree(fl_miss_nan, bg1, bg2, root_dir=fr_miss_nan), "Missing required external kernel receipt")

        fr_bad_nan, fl_bad_nan = make_fake_root("tampered_nanoda_log")
        nan_p = os.path.join(fr_bad_nan, "verify_receipts/lean/nanoda.log")
        nan_orig = open(nan_p).read()
        open(nan_p, "w").write(nan_orig + "\naxiom Lean.ofReduceBool : Bool\n")
        expect_audit_error("cat5_lean_tampered_external_kernel_receipt", lambda: verify_lean_tree(fl_bad_nan, bg1, bg2, root_dir=fr_bad_nan), "Unrecognized line in verify_receipts/lean/nanoda.log")

        fr_bad_cr, fl_bad_cr = make_fake_root("tampered_con_ron_log")
        cr_p = os.path.join(fr_bad_cr, "verify_receipts/lean/con_ron.log")
        open(cr_p, "w").write("con-ron: accepted 1 declarations (--verified)\n")
        expect_audit_error("cat5_lean_tampered_con_ron_receipt", lambda: verify_lean_tree(fl_bad_cr, bg1, bg2, root_dir=fr_bad_cr), "Invalid con_ron.log verdict")

        l_attr_q = make_lean_copy("structural_attr_quoted")
        tp_aq = os.path.join(l_attr_q, "LDPC5G/Theorems.lean")
        aq_orig = open(tp_aq).read()
        open(tp_aq, "w").write(aq_orig + "\n@[simp] theorem «quoted_extra» : 0 = 0 := by rfl\n")
        expect_audit_error("cat5_lean_structural_attr_quoted_decl", lambda: verify_lean_tree(l_attr_q, bg1, bg2), "Guillemet-quoted identifier forbidden")

        l_priv_l = make_lean_copy("structural_priv_lemma")
        tp_pl = os.path.join(l_priv_l, "LDPC5G/Core.lean")
        pl_orig = open(tp_pl).read()
        open(tp_pl, "w").write(pl_orig + "\n@[simp] private lemma helper_extra : True := trivial\n")
        expect_audit_error("cat5_lean_structural_extra_def_or_lemma", lambda: verify_lean_tree(l_priv_l, bg1, bg2), "Unexpected top-level structural declaration count")

        # Comment-lexer bypass, indented-declaration, extra-module, live external-kernel count/digest, con-ron diagnostic & lake_build controls
        l_cmt = make_lean_copy("comment_line_block_trick")
        tp_cm = os.path.join(l_cmt, "LDPC5G/Core.lean")
        cm_orig = open(tp_cm).read()
        open(tp_cm, "w").write(cm_orig + "\n-- /-\n@[simp] private lemma testExtra : (0 : Nat) + 1 = 1 := by rfl\n-- -/\n")
        expect_audit_error("cat5_lean_comment_trick_line_block_bypass", lambda: verify_lean_tree(l_cmt, bg1, bg2), "Unexpected top-level structural declaration count")

        l_ind = make_lean_copy("indented_extra_def")
        tp_in = os.path.join(l_ind, "LDPC5G/Theorems.lean")
        in_orig = open(tp_in).read()
        open(tp_in, "w").write(in_orig.replace("end LDPC5G", "  def hidden_extra : Nat := 1\nend LDPC5G", 1))
        expect_audit_error("cat5_lean_indented_extra_def_bypass", lambda: verify_lean_tree(l_ind, bg1, bg2), "Unexpected indented structural declaration")

        l_xmod = make_lean_copy("extra_lean_module")
        open(os.path.join(l_xmod, "LDPC5G/Extra.lean"), "w").write("theorem stray : True := trivial\n")
        expect_audit_error("cat5_lean_unexpected_extra_module", lambda: verify_lean_tree(l_xmod, bg1, bg2), "Unexpected extra Lean module")

        def run_live_verify_lean_sh_ext_gates():
            sh_txt = open(os.path.join(lean_src, "verify_lean.sh")).read()
            require(f'EXPECTED_NDJSON_SHA256="{EXPECTED_NDJSON_SHA256}"' in sh_txt and 'if [ "$NDJSON_SHA" != "$EXPECTED_NDJSON_SHA256" ]' in sh_txt,
                    "lean/verify_lean.sh missing frozen export digest enforcement")
            m_nan = re.search(r"""python3 -O -B - "\$OUT/nanoda\.log" << 'PY'\n(.*?)\nPY""", sh_txt, flags=re.S)
            m_cr = re.search(r"""python3 -O -B - "\$OUT/con_ron\.log" << 'PY'\n(.*?)\nPY""", sh_txt, flags=re.S)
            require(m_nan is not None and m_cr is not None, "Could not locate embedded nanoda/con-ron gates in lean/verify_lean.sh")
            nan_ok_p = os.path.join(root_dir, "verify_receipts/lean/nanoda.log")
            cr_ok_p = os.path.join(root_dir, "verify_receipts/lean/con_ron.log")
            r_nok = subprocess.run([sys.executable, "-O", "-B", "-c", m_nan.group(1), nan_ok_p], capture_output=True, text=True)
            r_cok = subprocess.run([sys.executable, "-O", "-B", "-c", m_cr.group(1), cr_ok_p], capture_output=True, text=True)
            require(r_nok.returncode == 0 and r_cok.returncode == 0, "Live verify_lean.sh external-kernel positive controls failed")
            bad_nan_p = os.path.join(td, "sh_nan_1.log")
            open(bad_nan_p, "w").write(open(nan_ok_p).read().replace(f"Checked {EXPECTED_NANODA_DECL_COUNT}", "Checked 1"))
            r_nb = subprocess.run([sys.executable, "-O", "-B", "-c", m_nan.group(1), bad_nan_p], capture_output=True, text=True)
            require(r_nb.returncode != 0 and "NANODA_GATE_FAIL:" in (r_nb.stdout + r_nb.stderr), "Live nanoda gate accepted 1 declaration")
            bad_cr1_p = os.path.join(td, "sh_cr_1.log")
            open(bad_cr1_p, "w").write(open(cr_ok_p).read().replace(f"accepted {EXPECTED_CON_RON_DECL_COUNT}", "accepted 1"))
            r_cb1 = subprocess.run([sys.executable, "-O", "-B", "-c", m_cr.group(1), bad_cr1_p], capture_output=True, text=True)
            require(r_cb1.returncode != 0 and "CON_RON_GATE_FAIL:" in (r_cb1.stdout + r_cb1.stderr), "Live con-ron gate accepted 1 declaration")
            bad_cr2_p = os.path.join(td, "sh_cr_err.log")
            open(bad_cr2_p, "w").write(open(cr_ok_p).read() + "\ncon-ron: 1 inductive blocks modelled in-process: ERROR: verification FAILED\n")
            r_cb2 = subprocess.run([sys.executable, "-O", "-B", "-c", m_cr.group(1), bad_cr2_p], capture_output=True, text=True)
            require(r_cb2.returncode != 0 and "CON_RON_GATE_FAIL:" in (r_cb2.stdout + r_cb2.stderr), "Live con-ron gate accepted contradictory diagnostic")
            raise AuditError("Live verify_lean.sh external-kernel gates rejected under-counts and contradictory diagnostic")
        expect_audit_error("cat5_lean_verify_sh_external_kernels_reject_under_count_and_spoof", run_live_verify_lean_sh_ext_gates, "rejected under-counts")

        fr_cr_err, fl_cr_err = make_fake_root("con_ron_bad_diag")
        cr_ep = os.path.join(fr_cr_err, "verify_receipts/lean/con_ron.log")
        cr_e_orig = open(cr_ep).read()
        open(cr_ep, "w").write(cr_e_orig + "\ncon-ron: 1 inductive blocks modelled in-process: ERROR: verification FAILED\n")
        expect_audit_error("cat5_lean_con_ron_contradictory_diagnostic", lambda: verify_lean_tree(fl_cr_err, bg1, bg2, root_dir=fr_cr_err), "Unrecognized line in verify_receipts/lean/con_ron.log")

        fr_lb_dur, fl_lb_dur = make_fake_root("lake_bad_dur")
        lb_dp = os.path.join(fr_lb_dur, "verify_receipts/lean/lake_build.log")
        lb_d_orig = open(lb_dp).read()
        open(lb_dp, "w").write(re.sub(r"\([0-9.]+s\)", "(...s)", lb_d_orig, count=1))
        expect_audit_error("cat5_lean_lake_build_malformed_duration", lambda: verify_lean_tree(fl_lb_dur, bg1, bg2, root_dir=fr_lb_dur), "Malformed or unrecognized line in verify_receipts/lean/lake_build.log")

        fr_lb_dup, fl_lb_dup = make_fake_root("lake_dup_and_jobs")
        lb_jp = os.path.join(fr_lb_dup, "verify_receipts/lean/lake_build.log")
        lb_j_orig = open(lb_jp).read()
        open(lb_jp, "w").write(re.sub(r"\([1-9][0-9]* jobs\)", "(9999 jobs)", lb_j_orig))
        expect_audit_error("cat5_lean_lake_build_duplicate_or_inconsistent_jobs", lambda: verify_lean_tree(fl_lb_dup, bg1, bg2, root_dir=fr_lb_dup), "Inconsistent job accounting in lake_build.log")

        # Replay comparison controls (empty, truncated, extended LRAT replay + mismatched Z native replay)
        doc_lrat_s7 = copy.deepcopy(results_map["proverB1_lrat_bg1_S7_Z48_W7"])
        expect_audit_error("cat5_lrat_replay_empty_branches",
            lambda: verify_lrat_replay_match("s7", doc_lrat_s7, (lambda d: (d.update({"b0_results": []}), d)[1])(copy.deepcopy(doc_lrat_s7)), b1_mod, data_dir),
            "b0_results count mismatch")
        expect_audit_error("cat5_lrat_replay_truncated_branches",
            lambda: verify_lrat_replay_match("s7", doc_lrat_s7, (lambda d: (d.update({"b0_results": d["b0_results"][:1]}), d)[1])(copy.deepcopy(doc_lrat_s7)), b1_mod, data_dir),
            "b0_results count mismatch")
        expect_audit_error("cat5_lrat_replay_extended_branches",
            lambda: verify_lrat_replay_match("s7", doc_lrat_s7, (lambda d: (d.update({"b0_results": d["b0_results"] + [d["b0_results"][0]]}), d)[1])(copy.deepcopy(doc_lrat_s7)), b1_mod, data_dir),
            "b0_results count mismatch")

        doc_z3 = copy.deepcopy(results_map["bg1_ls1_Z3_E4"])
        doc_z6 = copy.deepcopy(results_map["bg1_ls1_Z6_E4"])
        z6_w1_rep = copy.deepcopy(doc_z6)
        z6_w1_rep.update({"search_wmin": 1, "search_wmax": 1, "proved_lb": 2, "witness_weight": None, "exact_d": None, "witness_core": [],
                          "witness_audit": {k: (False if k == "syn_core_ok" else 0) for k in WITNESS_AUDIT_KEYS},
                          "steps": [doc_z6["steps"][0]]})
        expect_audit_error("cat5_native_replay_wrong_Z_prover_a",
            lambda: verify_prover_a_replay_match("bg1_ls1_Z3_E4", doc_z3, doc_z3["steps"][0], z6_w1_rep, bg1, bg2, verified_d_core_map),
            "Z=6 != expected 3")
        doc_b2_s7 = copy.deepcopy(results_map["proverB2_c99_bg1_S7_Z48_W7"])
        expect_audit_error("cat5_native_replay_wrong_W_prover_b2",
            lambda: verify_prover_b2_replay_match("b2_s7", doc_b2_s7, (lambda d: (d.update({"W": 6, "proved_lb": 7}), d)[1])(copy.deepcopy(doc_b2_s7)), verified_d_core_map),
            "B2 W mismatch")

        # Live lrat-check & live Prover B1 generator controls (with positive control!)
        if lrat_bin:
            cnf_p = os.path.join(td, "unsat4.cnf")
            open(cnf_p, "w").write("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n")
            good_p = os.path.join(td, "good.lrat")
            open(good_p, "w").write("5 2 0 1 2 0\n6 0 5 3 4 0\n")
            chk_ok = subprocess.run([lrat_bin, cnf_p, good_p], capture_output=True, text=True)
            verify_lrat_checker_output(chk_ok.returncode, chk_ok.stdout, chk_ok.stderr)

            tampered_lrats = [
                ("cat5_lrat_empty", ""),
                ("cat5_lrat_missing_hint", "5 2 0 1 0\n6 0 5 3 4 0\n"),
                ("cat5_lrat_wrong_hint", "5 2 0 1 3 0\n6 0 5 3 4 0\n"),
                ("cat5_lrat_truncated", "5 2 0 1 2 0\n"),
                ("cat5_lrat_garbage", "999 not a proof\n"),
                ("cat5_lrat_swapped_cnf", "5 2 0 1 2 0\n6 0 5 3 4 0\n"),
            ]
            for tname, body in tampered_lrats:
                tp = os.path.join(td, tname + ".lrat")
                open(tp, "w").write(body)
                use_cnf = cnf_p
                if tname == "cat5_lrat_swapped_cnf":
                    use_cnf = os.path.join(td, "sat.cnf")
                    open(use_cnf, "w").write("p cnf 1 2\n1 0\n1 0\n")
                chk = subprocess.run([lrat_bin, use_cnf, tp], capture_output=True, text=True)
                expect_audit_error(tname, lambda c=chk: verify_lrat_checker_output(c.returncode, c.stdout, c.stderr), "LRAT proof rejected")

            if cadical_bin:
                # Positive control BEFORE live spoof tests: proves CaDiCaL + lrat-check actually succeed!
                pos_out = os.path.join(td, "pos_b1.json")
                pos_r = subprocess.run(
                    [sys.executable, "-B", b1_path, "--data", data_dir,
                     "--bg", "1", "--ls", "1", "--Z", "24", "--layers", "4", "--W", "1", "--subcols", "4,7",
                     "--cadical", cadical_bin, "--lrat-check", lrat_bin, "--json-out", pos_out],
                    capture_output=True, text=True
                )
                require(pos_r.returncode == 0 and load_json_strict(pos_out).get("status") == "UNSAT_ALL_LRAT_VERIFIED",
                        f"Live B1 positive control failed (rc={pos_r.returncode}): {pos_r.stderr}")
                # Also verify single-pass iterator subcols on BG1 ls=1 Z=3 W=2 returns SAT wt=2 (never false 0-branch UNSAT!)
                iter_res = b1_mod.run_sat_lrat(data_dir, 1, 1, 3, 4, 2, iter(range(26)), cadical_bin, lrat_bin)
                require(iter_res["status"] == "SAT_WITNESS_FOUND" and iter_res["witness_weight"] == 2 and len(iter_res["subcols"]) == 26,
                        f"Live B1 iterator subcols control failed: {iter_res['status']}")

                for tag, msg in (
                    ("c_not_verified", "c NOT VERIFIED"),
                    ("s_not_verified", "s NOT VERIFIED"),
                    ("double_space_contradictory", "c VERIFIED\\nc NOT  VERIFIED"),
                    ("contradictory_s_satisfiable", "c VERIFIED\\ns SATISFIABLE"),
                    ("contradictory_s_unknown", "c VERIFIED\\ns UNKNOWN"),
                    ("contradictory_s_rejected", "c VERIFIED\\ns REJECTED"),
                ):
                    fk = os.path.join(td, f"fake_{tag}.sh")
                    open(fk, "w").write(f"#!/bin/sh\nprintf '{msg}\\n'\nexit 0\n")
                    os.chmod(fk, 0o755)
                    def run_spoof(checker=fk):
                        r = subprocess.run(
                            [sys.executable, "-B", b1_path, "--data", data_dir,
                             "--bg", "1", "--ls", "1", "--Z", "24", "--layers", "4", "--W", "1", "--subcols", "4,7",
                             "--cadical", cadical_bin, "--lrat-check", checker,
                             "--json-out", os.path.join(td, "spoof.json")],
                            capture_output=True, text=True
                        )
                        if r.returncode != 0 and "LRAT verification FAILED" in (r.stdout + r.stderr):
                            raise AuditError("Live B1 rejected spoofed checker output")
                    expect_audit_error(f"cat5_live_b1_rejects_{tag}", run_spoof, "Live B1 rejected")

    return passed, total


def main():
    require(sys.version_info >= (3, 10), f"Python 3.10+ required (running {sys.version.split()[0]})")
    ap = argparse.ArgumentParser(description="Layer 3 static auditor & live replay harness for 3GPP 5G NR LDPC Atlas")
    ap.add_argument("--root", default=".")
    ap.add_argument("--lrat-check", default="")
    ap.add_argument("--cadical", default="")
    ap.add_argument("--replay-native", action="store_true", help="Compile/run Prover A & Prover B2 live and compare UNSAT branch vectors")
    ap.add_argument("--prover-a", default="", help="Path to compiled Prover A binary (used with --replay-native)")
    ap.add_argument("--prover-b2", default="", help="Path to compiled Prover B2 binary (used with --replay-native)")
    ap.add_argument("--replay-max-nodes", type=int, default=100_000_000, help="Max UNSAT nodes per receipt in --replay-native (0 = replay all)")
    ap.add_argument("--replay-lrat", action="store_true", help="Regenerate and verify LRAT proofs live via CaDiCaL + lrat-check")
    ap.add_argument("--replay-lrat-max-Z", type=int, default=96, help="Max Z for --replay-lrat (0 = replay all 12 suites)")
    ap.add_argument("--json-out", default="")
    args = ap.parse_args()
    require(args.replay_max_nodes >= 0, f"--replay-max-nodes must be >= 0 (0 = unrestricted), got {args.replay_max_nodes}")
    require(args.replay_lrat_max_Z >= 0, f"--replay-lrat-max-Z must be >= 0 (0 = unrestricted), got {args.replay_lrat_max_Z}")

    if args.lrat_check:
        lrat_bin = resolve_executable(args.lrat_check)
        require(lrat_bin is not None, f"Requested --lrat-check executable not found: {args.lrat_check!r}")
    else:
        lrat_bin = resolve_executable("lrat-check") or resolve_executable("~/.local/bin/lrat-check")

    if args.cadical:
        cadical_bin = resolve_executable(args.cadical)
        require(cadical_bin is not None, f"Requested --cadical executable not found: {args.cadical!r}")
    else:
        cadical_bin = resolve_executable("cadical") or resolve_executable("~/.local/bin/cadical")

    data_dir = os.path.join(args.root, "data")
    res_dir = os.path.join(args.root, "results")
    lean_dir = os.path.join(args.root, "lean")
    b1_mod, b1_path = load_b1_module(args.root)

    print("=== [AUDIT 1/6] ETSI TS 138 212 V17.3.0 Table Integrity, SHA-256 & 102/102 Puncturing Injectivity ===")
    bg1, bg2, ls_map, inj_count = verify_data_dir(data_dir)
    print(f"  PASS 3/3 data SHA-256 hashes + BG1 (316/316) + BG2 (197/197) + 8 lifting sets (51 sizes)")
    print(f"  PASS {inj_count}/102 standardized (BG, i_LS, Z) lifts verified puncturing-injective")

    print("=== [AUDIT 2/6] Independent Exact GF(2) MacWilliams Verification (Z=3) ===")
    mw = verify_macwilliams_z3(bg1)
    print(f"  PASS C(E[4],3)  A_1..6 = {mw['C_E4_3']}")
    print(f"  PASS C(E[6],3)  A_1..6 = {mw['C_E6_3']} (confirms arXiv:2607.04716 Table 2 mislabeling)")
    print(f"  PASS C'(E[4],3) A'_1..6 = {mw['Cp_E4_3']} (7-digit match to arXiv:2607.04716 Table 3)")

    print("=== [AUDIT 3/6] Static Receipt Schema, Witness & Exact CNF-Digest Audit ===")
    rb = verify_results_bundle(res_dir, data_dir, bg1, bg2, b1_mod)
    print(f"  PASS {rb['prover_a_search_count']} native Prover A search receipts + {rb['composite_exact_count']} composite exact + {rb['witness_only_count']} witness-only records ({rb['witnesses_verified']} witnesses verified across ALL 46/42 rows)")
    print(f"  PASS BG1 Z=384 E[7..23] extended witness upper bounds reconciled: {EXPECTED_Z384_E7_TO_E23_UB}")
    print(f"  PASS {rb['dual_compiler_matches']}/{rb['dual_compiler_matches']} distinct-compiler bit-exact node & branch-vector matches (Apple Clang == LLVM 23)")
    print(f"  PASS {rb['lrat_suites']}/{rb['lrat_suites']} Prover B1 LRAT metadata receipts ({rb['lrat_proofs']}/{rb['lrat_proofs']} branches matched exact recomputed nvars, nclauses, cnf_sha256)")
    print(f"  PASS {rb['b2_proofs']}/{rb['b2_proofs']} Prover B2 C11-Bitset metadata receipts verified (closed schema, explicit subcols, admissible d_core)")

    print("=== [AUDIT 4/6] Lean 4 Source Tree, Toolchain, Declarations & Axiom-Directive Audit ===")
    n_lean_thms, n_distinct = verify_lean_tree(lean_dir, bg1, bg2, root_dir=args.root)
    print(f"  PASS {len(REQUIRED_LEAN_FILES)}/{len(REQUIRED_LEAN_FILES)} Lean artifacts, toolchain={EXPECTED_TOOLCHAIN}, package=nr_ldpc_exact_dmin, {n_lean_thms} declared theorems ({n_distinct} distinct witness matrix/support pairs), 0 forbidden tokens")

    print("=== [AUDIT 5/6] Python Optimization-Mode Safety Check ===")
    print(f"  PASS running Python {sys.version.split()[0]} with __debug__={__debug__} (0 acceptance-critical assert statements)")

    print("=== [AUDIT 6/6] Production-Path Adversarial Tamper-Rejection Controls ===")
    passed, total = run_tamper_suite(args.root, bg1, bg2, rb["results_map"], rb["verified_d_core_map"], b1_mod, b1_path, lrat_bin, cadical_bin)
    print(f"  PASS {passed}/{total} production-path adversarial tamper controls REJECTED (100.0%; lrat-check={bool(lrat_bin)}, cadical={bool(cadical_bin)})!")

    replayed_a, replayed_b2 = 0, 0
    if args.replay_native:
        print("=== [REPLAY 1] Live Native Prover Replay (--replay-native) ===")
        pa_bin = resolve_executable(args.prover_a) if args.prover_a else None
        pb2_bin = resolve_executable(args.prover_b2) if args.prover_b2 else None
        with tempfile.TemporaryDirectory() as td_bin:
            if not pa_bin:
                cxx = resolve_executable("clang++") or resolve_executable("g++")
                require(cxx is not None, "No C++17 compiler (clang++ or g++) found on PATH; pass --prover-a")
                pa_bin = os.path.join(td_bin, "prover_a")
                r = subprocess.run([cxx, "-O3", "-std=c++17", "-pthread", "-Wall", "-Wextra", "-Werror",
                                    os.path.join(args.root, "prover_a/ldpc_exact_prover.cpp"), "-o", pa_bin], capture_output=True, text=True)
                require(r.returncode == 0, f"Failed to build Prover A with {cxx} for replay: {r.stderr}")
            if not pb2_bin:
                cc = resolve_executable("clang") or resolve_executable("gcc")
                require(cc is not None, "No C11 compiler (clang or gcc) found on PATH; pass --prover-b2")
                pb2_bin = os.path.join(td_bin, "prover_b2")
                r = subprocess.run([cc, "-O3", "-std=c11", "-pthread", "-Wall", "-Wextra", "-Werror",
                                    os.path.join(args.root, "prover_b/independent_c99_prover.c"), "-o", pb2_bin], capture_output=True, text=True)
                require(r.returncode == 0, f"Failed to build Prover B2 with {cc} for replay: {r.stderr}")
            replayed_a, replayed_b2 = replay_native_searches(
                args.root, bg1, bg2, rb["results_map"], rb["verified_d_core_map"], pa_bin, pb2_bin, args.replay_max_nodes
            )
        print(f"  PASS live native replay bit-exact UNSAT match on {replayed_a} Prover A + {replayed_b2} Prover B2 receipts (max_nodes={args.replay_max_nodes})")

    replayed_lrat_suites, replayed_lrat_branches = 0, 0
    if args.replay_lrat:
        print("=== [REPLAY 2] Live SAT/LRAT Proof Regeneration & Checking (--replay-lrat) ===")
        replayed_lrat_suites, replayed_lrat_branches = replay_lrat_suites(
            args.root, rb["results_map"], b1_mod, b1_path, cadical_bin, lrat_bin, args.replay_lrat_max_Z
        )
        print(f"  PASS live LRAT replay verified {replayed_lrat_suites} suites ({replayed_lrat_branches} branches, exact cnf_sha256 & lrat_sha256)")

    summary = {
        "tables_verified": {"bg1_nnz": len(bg1), "bg2_nnz": len(bg2), "lifting_sizes": 51, "puncturing_injective_lifts": inj_count},
        "macwilliams_z3": mw,
        "prover_a_search_receipts": rb["prover_a_search_count"],
        "composite_exact_receipts": rb["composite_exact_count"],
        "witness_only_receipts": rb["witness_only_count"],
        "witnesses_verified": rb["witnesses_verified"],
        "dual_compiler_matches": rb["dual_compiler_matches"],
        "lrat_suites_metadata_checked": rb["lrat_suites"],
        "lrat_branches_cnf_recomputed": rb["lrat_proofs"],
        "b2_metadata_checked": rb["b2_proofs"],
        "lean_declared_theorems": n_lean_thms,
        "lean_distinct_witness_pairs": n_distinct,
        "tamper_controls_rejected": passed,
        "tamper_controls_total": total,
        "live_native_replayed_a": replayed_a,
        "live_native_replayed_b2": replayed_b2,
        "live_lrat_replayed_suites": replayed_lrat_suites,
        "live_lrat_replayed_branches": replayed_lrat_branches,
        "replay_config": {
            "replay_native": bool(args.replay_native),
            "replay_max_nodes": int(args.replay_max_nodes),
            "replay_lrat": bool(args.replay_lrat),
            "replay_lrat_max_Z": int(args.replay_lrat_max_Z),
            "lrat_check_enabled": bool(lrat_bin),
            "cadical_enabled": bool(cadical_bin),
        },
        "python_debug_flag": __debug__,
        "status": "ALL_CHECKS_PASSED",
    }
    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(summary, f, indent=2)
            f.write("\n")
    print("=== LAYER 3 STATIC AUDIT & INTEGRITY SUITE: 100% PASS ===")
    if not args.replay_native:
        print("  NOTE: Static audit validates witnesses, schemas, and exact recomputed CNF digests; pass --replay-native to replay native UNSAT searches live.")
    if not args.replay_lrat:
        print("  NOTE: Pass --replay-lrat to regenerate and independently check LRAT proofs live via CaDiCaL + lrat-check.")


if __name__ == "__main__":
    try:
        main()
    except AuditError as err:
        sys.stderr.write(f"AUDIT_FAIL: {err}\n")
        sys.exit(1)
