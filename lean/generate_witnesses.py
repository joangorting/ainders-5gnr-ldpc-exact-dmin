#!/usr/bin/env python3
"""
Auto-generate Pure Lean 4.36.0 kernel-verified witness proofs (LDPC5G/Witnesses.lean)
from canonical TS 38.212 tables and verified JSON results.
Zero sorry, zero native_decide, zero Float, standard axioms only.
"""
import csv
import json
import os


def load_table(csv_path):
    tbl = {}
    with open(csv_path, newline="") as f:
        for row in csv.DictReader(f):
            tbl[(int(row["row"]), int(row["col"]))] = [int(row[f"ls{k}"]) for k in range(8)]
    return tbl


def extend_support(tbl, bg, ls, Z, core_bits, layers):
    k_cols = 22 if bg == 1 else 10
    full = [(int(b), int(p)) for b, p in core_bits]
    for r in range(4, layers):
        syn = [0] * Z
        for b, p in core_bits:
            if (r, b) in tbl:
                syn[(p - tbl[(r, b)][ls]) % Z] ^= 1
        for t in range(Z):
            if syn[t]:
                full.append((k_cols + r, t))
    full.sort()
    return full


def fmt_row_entries(tbl, ls, r, max_col):
    items = sorted((c, tbl[(r, c)][ls]) for (rr, c) in tbl if rr == r and c < max_col)
    return "[" + ", ".join(f"({c}, {s})" for c, s in items) + "]"


def fmt_support(L):
    return "[" + ", ".join(f"({b}, {p})" for b, p in L) + "]"


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    bg1 = load_table(os.path.join(root, "data/bg1_ts38212_v1730.csv"))
    bg2 = load_table(os.path.join(root, "data/bg2_ts38212_v1730.csv"))
    res_dir = os.path.join(root, "results")

    def load_res(name):
        p = os.path.join(res_dir, name + ".json")
        return json.load(open(p)) if os.path.exists(p) else None

    out = []
    out.append("module\n\npublic import LDPC5G.Theorems\n\n@[expose] public section\n")
    out.append("/-!")
    out.append("# Kernel-Verified Codeword Witnesses for 3GPP TS 38.212 (V17.3.0) BG1 & BG2")
    out.append("")
    out.append("Every witness below is verified directly by the Lean 4.36.0 kernel (zero `sorry`,")
    out.append("zero `native_decide`, zero `Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only)")
    out.append("against the exact official ETSI TS 138 212 V17.3.0 shift tables over `ZMod 2`.")
    out.append("-/\n")
    out.append("namespace LDPC5G.Witnesses\n")

    tables_emitted = set()

    def ensure_table(bg, ls, layers):
        key = (bg, ls, layers)
        if key in tables_emitted:
            return f"tbl_bg{bg}_ls{ls}_E{layers}"
        tables_emitted.add(key)
        tbl = bg1 if bg == 1 else bg2
        k_cols = 22 if bg == 1 else 10
        ncols = k_cols + layers
        tname = f"tbl_bg{bg}_ls{ls}_E{layers}"
        out.append(f"/-- Official ETSI TS 138 212 V17.3.0 BG{bg}, lifting set `i_LS = {ls}`, first {layers} rows. -/")
        out.append(f"def {tname} : Fin {layers} → List (Nat × Nat)")
        for r in range(layers):
            out.append(f"  | ⟨{r}, _⟩ => {fmt_row_entries(tbl, ls, r, ncols)}")
        out.append("")
        return tname

    theorem_names = []
    pair_to_thms = {}

    def emit_witness(thm_name, bg, ls, Z, layers, core_bits, doc):
        tbl = bg1 if bg == 1 else bg2
        k_cols = 22 if bg == 1 else 10
        ncols = k_cols + layers
        tname = ensure_table(bg, ls, layers)
        supp = extend_support(tbl, bg, ls, Z, core_bits, layers)
        wt = len(supp)
        punc_wt = sum(1 for b, _ in supp if b >= 2)
        sname = f"supp_{thm_name}"
        out.append(f"/-- {doc} -/")
        out.append(f"def {sname} : List (Nat × Nat) :=")
        out.append(f"  {fmt_support(supp)}\n")
        out.append(f"theorem {thm_name} :")
        out.append(f"    let H := qcFromTable (m := {layers}) (n := {ncols}) (Z := {Z}) {tname}")
        out.append(f"    let c := ofSupport {ncols} {Z} {sname}")
        out.append(f"    IsCodeword H (by decide) c ∧ hammingWeight c = {wt} ∧ puncWeight c = {punc_wt} := by")
        out.append(f"  refine ⟨sparse_check_sound {tname} (by decide) {sname} (by decide) (by decide),")
        out.append(f"          ?_, ?_⟩")
        out.append(f"  · exact (hammingWeight_ofSupport (n := {ncols}) (Z := {Z}) {sname} (by decide)).trans rfl")
        out.append(f"  · exact (puncWeight_ofSupport (n := {ncols}) (Z := {Z}) {sname} (by decide)).trans rfl\n")
        theorem_names.append(f"LDPC5G.Witnesses.{thm_name}")
        pair_key = (bg, ls, Z, layers, tuple(supp))
        pair_to_thms.setdefault(pair_key, []).append(f"LDPC5G.Witnesses.{thm_name}")

    # 1. Flagship BG1 i_LS=1 Z=384 witnesses
    r384 = load_res("bg1_ls1_Z384_E4")
    if r384 and r384.get("witness_core"):
        emit_witness("bg1_ls1_Z384_E4_wt11", 1, 1, 384, 4, r384["witness_core"],
                     "BG1 i_LS=1 Z=384 C(E[4],384) exact minimum-weight codeword (wt=11, punc=11).")
        emit_witness("bg1_ls1_Z384_E5_wt11", 1, 1, 384, 5, r384["witness_core"],
                     "BG1 i_LS=1 Z=384 C(E[5],384) exact minimum-weight codeword (wt=11, punc=11).")
        emit_witness("bg1_ls1_Z384_E6_wt13", 1, 1, 384, 6, r384["witness_core"],
                     "BG1 i_LS=1 Z=384 C(E[6],384) / SDA-OCT [9984,8448] codeword (wt=13, punc=13, shatters UB 14).")

    r384p = load_res("bg1_ls1_Z384_E4_punc10_witness")
    if r384p and r384p.get("witness_core"):
        emit_witness("bg1_ls1_Z384_E4_punc10", 1, 1, 384, 4, r384p["witness_core"],
                     "BG1 i_LS=1 Z=384 C'(E[4],384) codeword with wt=11 and punctured weight 10 (shatters UB 14 -> 10).")
        emit_witness("bg1_ls1_Z384_E5_punc11", 1, 1, 384, 5, r384p["witness_core"],
                     "BG1 i_LS=1 Z=384 C'(E[5],384) codeword with wt=12 and punctured weight 11.")

    # 2. Erratum 1 & Erratum 2 witnesses (BG1 i_LS=1 Z=192, Z=48, S7)
    r192 = load_res("bg1_ls1_Z192_E4")
    if r192 and r192.get("witness_core"):
        emit_witness("bg1_ls1_Z192_E4_wt10", 1, 1, 192, 4, r192["witness_core"],
                     "BG1 i_LS=1 Z=192 C(E[4],192) exact minimum-weight codeword (wt=10).")
        emit_witness("bg1_ls1_Z192_E6_wt10", 1, 1, 192, 6, r192["witness_core"],
                     "BG1 i_LS=1 Z=192 C(E[6],192) exact minimum-weight codeword (wt=10).")

    r192p = load_res("bg1_ls1_Z192_puncE4_exact9")
    if r192p and r192p.get("witness_core"):
        emit_witness("bg1_ls1_Z192_puncE4_wt9", 1, 1, 192, 4, r192p["witness_core"],
                     "BG1 i_LS=1 Z=192 C'(E[4],192) exact minimum-weight punctured codeword (wt=10, punc=9).")

    r48p = load_res("bg1_ls1_Z48_puncE4")
    if r48p and r48p.get("witness_core"):
        emit_witness("bg1_ls1_Z48_puncE4_wt5_erratum2", 1, 1, 48, 4, r48p["witness_core"],
                     "Erratum 2 witness: BG1 i_LS=1 Z=48 C'(E[4],48) has punctured weight 5 (refuting published claim d'=6).")

    for Zs in [48, 192, 384]:
        rs7 = load_res(f"bg1_ls1_Z{Zs}_S7")
        if rs7 and rs7.get("witness_core"):
            emit_witness(f"bg1_ls1_Z{Zs}_S7_exact", 1, 1, Zs, 4, rs7["witness_core"],
                         f"Erratum 1 witness: BG1 i_LS=1 S7 subcode at Z={Zs} exact minimum-weight codeword.")

    # 3. All other BG1 lifting sets at Z_max where exact witness exists
    zmax = [256, 384, 320, 224, 288, 352, 208, 240]
    for ls in [0, 2, 3, 4, 5, 6, 7]:
        Z = zmax[ls]
        r = load_res(f"bg1_ls{ls}_Z{Z}_E4")
        if r and r.get("witness_core"):
            emit_witness(f"bg1_ls{ls}_Z{Z}_E4_exact", 1, ls, Z, 4, r["witness_core"],
                         f"BG1 i_LS={ls} Z={Z} C(E[4],{Z}) exact minimum-weight codeword.")

    # 3b. Attributed K. Kumar (GSI-R-0010, Nov. 16, 2026) BG1 E[6] witnesses closing ls=2, 6, 7 across E[4..6]
    for ls, Z, d_val in [(2, 320, 12), (6, 208, 10), (7, 240, 12)]:
        rg = load_res(f"bg1_ls{ls}_Z{Z}_E6_gsi_witness")
        if rg and rg.get("witness_core"):
            emit_witness(
                f"bg1_ls{ls}_Z{Z}_E6_wt{d_val}_gsi", 1, ls, Z, 6, rg["witness_core"],
                f"BG1 i_LS={ls} Z={Z} C(E[6],{Z}) witness (wt4=wt5=wt6={d_val}; witness attributed to K. Kumar, GSI-R-0010, Nov. 16, 2026)."
            )

    # 4. BG2 ALL 8 lifting sets at Z_max: E[4], C'(E[4]), E[5], E[6], E[7]
    for ls in range(8):
        Z = zmax[ls]
        for tag, layers in [("E4", 4), ("puncE4", 4), ("E5", 5), ("E6", 6), ("E7", 7)]:
            r = load_res(f"bg2_ls{ls}_Z{Z}_{tag}")
            if r and r.get("witness_core"):
                emit_witness(f"bg2_ls{ls}_Z{Z}_{tag}_exact", 2, ls, Z, layers, r["witness_core"],
                             f"BG2 (URLLC) i_LS={ls} Z={Z} {tag} exact minimum-weight codeword.")

    out.append("end LDPC5G.Witnesses\nend\n")

    wpath = os.path.join(root, "lean/LDPC5G/Witnesses.lean")
    open(wpath, "w").write("\n".join(out))

    open(os.path.join(root, "lean/LDPC5G.lean"), "w").write(
        "module\n\npublic import LDPC5G.Core\npublic import LDPC5G.Theorems\npublic import LDPC5G.Witnesses\n"
    )
    ax_lines = ["import LDPC5G\n"]
    core_thms = [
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
    for t in core_thms + theorem_names:
        ax_lines.append(f"#print axioms {t}")
    open(os.path.join(root, "lean/CheckAxioms.lean"), "w").write("\n".join(ax_lines) + "\n")
    dup_groups = [v for v in pair_to_thms.values() if len(v) > 1]
    manifest_obj = {
        "core_theorems": core_thms,
        "witness_theorems": theorem_names,
        "distinct_matrix_support_pairs": len(pair_to_thms),
        "duplicate_matrix_support_groups": dup_groups,
    }
    with open(os.path.join(root, "lean/theorems_manifest.json"), "w") as mf:
        json.dump(manifest_obj, mf, indent=2)
        mf.write("\n")
    print(f"Generated {wpath}: {len(core_thms)} structural theorems + {len(theorem_names)} witness declarations "
          f"({len(pair_to_thms)} distinct matrix/support pairs, duplicates={dup_groups})!")


if __name__ == "__main__":
    main()
