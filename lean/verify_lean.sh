#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
TOOLCHAIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
TOOLCHAIN_DIR="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT="$ROOT/verify_out"
mkdir -p "$OUT"

export PATH="$TOOLCHAIN:$PATH"

echo "=== [1/5] Clean lake --wfail build LDPC5G ==="
cd "$ROOT"
rm -rf "$ROOT/.lake/build"
lake --wfail build LDPC5G 2>&1 | tee "$OUT/lake_build.log"

echo "=== [2/5] #print axioms verification (standard axioms only) ==="
lake env lean "$ROOT/CheckAxioms.lean" 2>&1 | tee "$OUT/axioms.log"
python3 -O -B - "$OUT/axioms.log" "$ROOT/theorems_manifest.json" << 'PY'
import json, pathlib, re, sys
txt = pathlib.Path(sys.argv[1]).read_text()
manifest = json.loads(pathlib.Path(sys.argv[2]).read_text())
exp_list = manifest["core_theorems"] + manifest["witness_theorems"]
if len(exp_list) != len(set(exp_list)):
    raise SystemExit("AXIOM_GATE_FAIL: duplicate theorem in theorems_manifest.json")
expected = set(exp_list)
allowed = {"propext", "Classical.choice", "Quot.sound"}
pat_dep = re.compile(r"^'([A-Za-z0-9_.']+)' depends on axioms: \[([A-Za-z0-9_.']+(?:, [A-Za-z0-9_.']+)*)\]$")
pat_none = re.compile(r"^'([A-Za-z0-9_.']+)' does not depend on any axioms$")
found = {}
for line in txt.splitlines():
    s = line.strip()
    if not s:
        continue
    m = pat_dep.fullmatch(s)
    m2 = pat_none.fullmatch(s)
    if m is None and m2 is None:
        raise SystemExit(f"AXIOM_GATE_FAIL: malformed or unrecognized line in axioms.log: {s!r}")
    if m:
        name = m.group(1)
        if name in found:
            raise SystemExit(f"AXIOM_GATE_FAIL: duplicate axiom report for {name}")
        raw_axs = m.group(2).split(", ")
        if len(raw_axs) != len(set(raw_axs)):
            raise SystemExit(f"AXIOM_GATE_FAIL: repeated axiom entry for {name}: {raw_axs}")
        found[name] = set(raw_axs)
    else:
        name = m2.group(1)
        if name in found:
            raise SystemExit(f"AXIOM_GATE_FAIL: duplicate axiom report for {name}")
        found[name] = set()
missing = expected - set(found)
if missing:
    raise SystemExit(f"AXIOM_GATE_FAIL: missing axioms output for {sorted(missing)}")
extra = set(found) - expected
if extra:
    raise SystemExit(f"AXIOM_GATE_FAIL: unexpected axioms output for {sorted(extra)}")
for k, v in sorted(found.items()):
    bad = v - allowed
    if bad:
        raise SystemExit(f"AXIOM_GATE_FAIL: forbidden axioms on {k}: {bad}")
print(f"AXIOM_GATE_PASS: {len(found)}/{len(expected)} theorems use only {sorted(allowed)} (0 sorry, 0 native_decide)")
PY

echo "=== [3/5] Official fresh kernel replay: leanchecker --fresh -v LDPC5G ==="
lake env leanchecker --fresh -v LDPC5G 2>&1 | tee "$OUT/leanchecker_fresh.log"
SOURCES_SHA=$(cat "$ROOT/lean-toolchain" "$ROOT/LDPC5G.lean" "$ROOT/CheckAxioms.lean" "$ROOT/LDPC5G/Core.lean" "$ROOT/LDPC5G/Theorems.lean" "$ROOT/LDPC5G/Witnesses.lean" | shasum -a 256 | awk '{print $1}')
printf 'LEANCHECKER_FRESH_PASS: exit_code=0 toolchain=%s sources_sha256=%s
' "$(cat "$ROOT/lean-toolchain")" "$SOURCES_SHA" | tee -a "$OUT/leanchecker_fresh.log"

echo "=== [4/5] Export NDJSON & verify with external kernel #1: nanoda_bin ==="
python3 - "$ROOT/theorems_manifest.json" "$TOOLCHAIN_DIR" "$OUT/targets.txt" << 'PY'
import json, pathlib, re, sys
manifest = json.loads(pathlib.Path(sys.argv[1]).read_text())
prefix = pathlib.Path(sys.argv[2])
names = manifest["core_theorems"] + manifest["witness_theorems"]
axs = ["propext", "Classical.choice", "Quot.sound"]
t = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
s = t.split("def primitiveTargets", 1)[1].split("def builtinTargets", 1)[0]
prims = re.findall(r"^\s*``([A-Za-z0-9._]+),?\s*$", s, re.M)
allnames = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *names, *axs, *prims]
pathlib.Path(sys.argv[3]).write_text("\n".join(allnames) + "\n")
print(f"Prepared {len(allnames)} leanexport targets")
PY

targets=()
while IFS= read -r line; do targets+=("$line"); done < "$OUT/targets.txt"
EXPECTED_NDJSON_SHA256="553441ebb5151f3bf06cfa89fdb8966ba2c1b57b034d212562bd0901e2159416"
lake env leanexport LDPC5G -- "${targets[@]}" > "$OUT/ldpc5g.ndjson"
NDJSON_SHA=$(shasum -a 256 "$OUT/ldpc5g.ndjson" | awk '{print $1}')
printf 'LEANEXPORT_NDJSON_SHA256: %s\n' "$NDJSON_SHA" | tee -a "$OUT/leanchecker_fresh.log"
if [ "$NDJSON_SHA" != "$EXPECTED_NDJSON_SHA256" ]; then
  echo "LEANEXPORT_GATE_FAIL: digest $NDJSON_SHA != expected $EXPECTED_NDJSON_SHA256" >&2
  exit 1
fi
ls -lh "$OUT/ldpc5g.ndjson"

python3 - "$OUT/nanoda.json" "ldpc5g.ndjson" << 'PY'
import json, pathlib, sys
cfg = {
    "export_file_path": sys.argv[2],
    "use_stdin": False,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
    "pp_to_stdout": True,
    "print_axioms": True,
}
pathlib.Path(sys.argv[1]).write_text(json.dumps(cfg, indent=2) + "\n")
PY
(cd "$OUT" && nanoda_bin nanoda.json 2>&1 | tee nanoda.log)
python3 -O -B - "$OUT/nanoda.log" << 'PY'
import pathlib, re, sys
EXPECTED_NANODA_DECLS = 6430
allowed_ax_lines = {
    "axiom propext {a b : Prop} : Iff a b → Eq a b",
    "axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)",
    "axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α",
}
seen_ax = []
checked_counts = []
for ln in pathlib.Path(sys.argv[1]).read_text().splitlines():
    st = ln.strip()
    if not st:
        continue
    if st in allowed_ax_lines:
        seen_ax.append(st)
    else:
        m = re.fullmatch(r"Checked ([1-9][0-9]*) declarations with no errors", st)
        if m is None:
            raise SystemExit(f"NANODA_GATE_FAIL: unrecognized line in nanoda.log: {st!r}")
        checked_counts.append(int(m.group(1)))
if len(seen_ax) != 3 or set(seen_ax) != allowed_ax_lines or checked_counts != [EXPECTED_NANODA_DECLS]:
    raise SystemExit(f"NANODA_GATE_FAIL: unexpected nanoda.log summary (axioms={len(seen_ax)}, checked={checked_counts}, expected=[{EXPECTED_NANODA_DECLS}])")
PY

echo "=== [5/5] External kernel #2: con-ron --verified ==="
(cd "$OUT" && con-ron --verified --jobs=2 ldpc5g.ndjson 2>&1 | tee con_ron.log)
python3 -O -B - "$OUT/con_ron.log" << 'PY'
import pathlib, re, sys
EXPECTED_CON_RON_DECLS = 5853
EXPECTED_CON_RON_DIAG = "con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)"
diag_count = 0
accepted_counts = []
for ln in pathlib.Path(sys.argv[1]).read_text().splitlines():
    st = ln.strip()
    if not st:
        continue
    if st == EXPECTED_CON_RON_DIAG:
        diag_count += 1
        continue
    m = re.fullmatch(r"con-ron: accepted ([1-9][0-9]*) declarations \(--verified\)", st)
    if m is None:
        raise SystemExit(f"CON_RON_GATE_FAIL: unrecognized line in con_ron.log: {st!r}")
    accepted_counts.append(int(m.group(1)))
if diag_count != 1 or accepted_counts != [EXPECTED_CON_RON_DECLS]:
    raise SystemExit(f"CON_RON_GATE_FAIL: unexpected con_ron.log summary (diag={diag_count}, accepted={accepted_counts}, expected=[{EXPECTED_CON_RON_DECLS}])")
PY

echo "=== ALL 3 INDEPENDENT LEAN KERNEL IMPLEMENTATIONS / 4 VERIFICATION RUNS PASSED (lake --wfail, leanchecker --fresh, nanoda_bin, con-ron --verified) ==="
