# Independently Certified Minimum Distance Atlas and Multi-Kernel Verification for 3GPP 5G NR (TS 38.212) BG1 & BG2 LDPC Codes

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark (`ORCID: 0009-0001-5943-3957`)  
**License:** MIT (`LICENSE`)  
**Standard Reference:** ETSI TS 138 212 V17.3.0 (2022-09) / 3GPP TS 38.212 Release 17  
- Official public URL: `https://www.etsi.org/deliver/etsi_ts/138200_138299/138212/17.03.00_60/ts_138212v170300p.pdf`  
- Official PDF SHA-256: `cd875e57f69213b99ccae3f6842f11cfec0c98301e3739ab17a01e97b3f86d77` *(not vendored; clean machine-readable CSV/JSON tables verified by SHA-256 in `data/`)*

**Prior Literature Attribution:**  
- V. R. Danilko, I. Yu. Mogilnykh, and Ya. A. Tikhomolov, *"Minimum distances of LDPC codes in 5G standard,"* `arXiv:2607.04716v1` (July 2026).  
- K. Kumar, *"Minimum distances of 5G NR LDPC sub-codes,"* Technical Report `GSI-R-0010`, Generalised Superintelligence (Nov. 16, 2026), `https://generalised.si/research/5g-nr-ldpc-minimum-distances` (reports 860 uncertified sub-code bounds and witnesses including BG1 `Z=48, 192, 384` and `i_LS=2, 6, 7`).  
- J. Park, E. Ha, and J. Ha, *"A branch-and-cut algorithm for enumerating minimum-distance codewords in quasi-cyclic LDPC codes,"* manuscript under review, KAIST CoCoA Lab, and database `https://ccit.kaist.ac.kr/dmincodewords/`.

This package provides **independent multi-prover lower-bound certification**, **Lean 4 multi-kernel formalization**, **reproducible live replay**, and **complete BG2 (URLLC) `E[4..7]` + punctured `C'(E[4])` coverage** across all eight 3GPP lifting sets. It does not claim priority for uncertified sub-code distances previously reported in `GSI-R-0010` or full-code BG2 codewords in KAIST CoCoA.

---

## Headline Results

### 1. BG1 `i_LS = 1` (`Z | 384`) vs. `arXiv:2607.04716` (and Confirming `GSI-R-0010`)

| Code | `[n, k]` | `arXiv:2607.04716` | **Certified (This Work)** | Significance |
|---|---|---|---|---|
| `C(E[4], 48)` | `[1248, 1056]` | `6` | **`6` (exact)** | Confirmed (Prover A + B1 LRAT + B2) |
| `C'(E[4], 48)` | `[1152, 1056]` | `6*` | **`5` (exact, A)** | **Published value refuted (Erratum 2; first noted uncertified in `GSI-R-0010`)** (wt 6 / punc 5 witness in Lean; LB via Prover A on `H'`) |
| `C(E[4], 96)` | `[2496, 2112]` | `6` | **`6` (exact)** | Confirmed (Prover A + B1 LRAT + B2) |
| `C'(E[4], 96)` | `[2304, 2112]` | `6` | **`6` (exact, A)** | Confirmed (single-solver Prover A on `H'`) |
| `C(E[4], 192)` | `[4992, 4224]` | `8*` | **`10` (exact)** | **Published value refuted (Erratum 1; first noted uncertified in `GSI-R-0010`)** (`d(C(E^{S_7}[4], Z))=8` for `Z∈{24,48}`, `14` for `Z∈{96,192,384}`) |
| `C'(E[4], 192)` | `[4608, 4224]` | `7..8*` | **`9` (exact, A)** | **Exceeds published UB 8** (single-solver Prover A on `H'`: pure UNSAT `w8` + composite exact-9 cert) |
| `C(E[6], 192)` | `[5376, 4224]` | `>= 8` | **`10` (exact)** | Closed via `wt_6 = 10` witness |
| **`C(E[4], 384)`** | `[9984, 8448]` | `8..14` | **`11` (exact)** | **Certified exact** (A + B2 + Lean; confirms `GSI-R-0010`) |
| **`C'(E[4], 384)`** | `[9216, 8448]` | `7..14` | **`9 <= d <= 10`** | **86% gap closed** (LB `+2` via `LDPC5G.doubling_distance_monotonicity` / Paper Thm 3, UB `-4`) |
| **`C(E[5], 384)`** | `[10368, 8448]` | `8..14` | **`11` (exact)** | **Certified exact** (A + `LDPC5G.layer_extension_monotonicity` / Paper Thm 2; confirms `GSI-R-0010`) |
| **`C'(E[5], 384)`** | `[9600, 8448]` | `7..14` | **`9 <= d <= 11`** | Tightened both sides (LB `+2`, UB `-3`) |
| **`C(E[6], 384)`** | `[10752, 8448]` | `8..14` | **`12 <= d <= 13`** | **83% gap closed** (A + B2; LB `+4`, UB `-1`) |
| **`C'(E[6], 384)`** *(SDA-OCT v4.0.0)* | `[9984, 8448]` | `8..14` *(p. 3; Table 4: `7..14`)* | **`9 <= d <= 13`** | Tightened vs. p. 3 (`+1`/`-1`); `GSI-R-0010` reports uncertified `11..13` |
| `C(E[j], 384)` (`7 <= j <= 23`) | `[(22+j)384, 8448]` | `8..14..32` *(Table 4: `14,18,22,24,26,32`)* | **`12 <= d <= UB_j`** | `+4`-bit LB (`8 -> 12`) via `LDPC5G.layer_extension_monotonicity` (self-contained Layer-3 `W_{384}^{(a)}` weights `UB_{7..23} = [15,16,19,20,21,24,25,26,27,31,32,32,33,35,36,37,38]`; Danilko et al.'s heuristic UBs `14..32` are tighter) |

*(Also reports and certifies **Erratum 3 (new in this work)**: Table 2 of `arXiv:2607.04716` mislabeled `C(E[6],3)` `[0,9,6,297,1317,21895]` as `C(E[4],3)` `[0,9,24,738,5673,74909]`; Table 3 for `C'(E[4],3)` matches bit-for-bit `[0,45,968,15852,218232,2442557]`. Errata 1 and 2 were first reported uncertified in `GSI-R-0010` and are independently certified with root-cause analysis here.)*

### 2. BG1 — All 8 Lifting Sets (`i_LS = 0..7`) at `Z_max`

| `i_LS` | `Z_max` | `C(E[4])` | `C'(E[4])` | `C(E[5])` | `C(E[6])` | Full 46-row wt UB |
|---|---|---|---|---|---|---|
| `0` | `256` | **`11` (exact)** | `8 <= d <= 11` | **`11` (exact)** | `11 <= d <= 12` | `<= 67` |
| `1` | `384` | **`11` (exact)** | **`9 <= d <= 10`** | **`11` (exact)** | **`12 <= d <= 13`** | `<= 68` *(does not beat pub. `<= 57`)* |
| `2` | `320` | **`12` (exact†)** *(beats `Z=384`)* | `8 <= d <= 12*` | **`12` (exact†)** | **`12` (exact†)** | `<= 72†` |
| `3` | `224` | **`9` (exact)** | `8 <= d <= 9` | **`9` (exact)** | `9 <= d <= 10` | `<= 48` |
| `4` | `288` | **`11` (exact)** | `8 <= d <= 10` | `11 <= d <= 12` | `11 <= d <= 13` | `<= 91` |
| `5` | `352` | **`11` (exact)** | `8 <= d <= 11` | **`11` (exact)** | `11 <= d <= 13` | `<= 64` |
| `6` | `208` | **`10` (exact)** | `8 <= d <= 9` | **`10` (exact†)** | **`10` (exact†)** | `<= 63†` |
| `7` | `240` | **`12` (exact†)** *(beats `Z=384`)* | `8 <= d <= 12*` | **`12` (exact†)** | **`12` (exact†)** | `<= 79†` |

*† Unpunctured upper-bound witnesses attributed to K. Kumar (`GSI-R-0010`, Nov. 16, 2026), independently verified in Layer 3 and formally proved in Lean 4 across three kernels; matching unpunctured lower bounds are dual-checked by Prover A and Prover B2 plus `LDPC5G.layer_extension_monotonicity` (Paper Thm 2).*  
*\* All `C'(E[4], Z_max)` punctured lower bounds (`>= 8`, and `>= 9` at `Z=384` via `Z=192`) are from single-solver Prover A on `H'` (no B1/B2 on `H'`); on `i_LS in {2, 7}` the punctured upper bound `<= 12` comes from the same zero-punctured-support `GSI-R-0010` witnesses.*

### 3. BG2 (URLLC) — All 8 Lifting Sets (`i_LS = 0..7`) at `Z_max`

*(Unpunctured `E[4..7]` values are multi-prover certified exact; punctured `C'(E[4])` values are exact via single-solver Prover A on `H'` plus Lean-verified witnesses; `E[8]` lower bounds are via Prover A + Layer 3.)*

| `i_LS` | `Z_max` | `C(E[4])` | `C'(E[4])` | `C(E[5])` | `C(E[6])` | `C(E[7])` | `C(E[8])` |
|---|---|---|---|---|---|---|---|
| `0` | `256` | **`8` (exact)** | **`7` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |
| `1` | `384` | **`8` (exact)** | **`7` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |
| `2` | `320` | **`8` (exact)** | **`8` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |
| `3` | `224` | **`8` (exact)** | **`7` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 17` |
| `4` | `288` | **`8` (exact)** | **`8` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |
| `5` | `352` | **`8` (exact)** | **`8` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |
| `6` | `208` | **`8` (exact)** | **`8` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |
| `7` | `240` | **`8` (exact)** | **`8` (exact)** | **`8` (exact)** | **`12` (exact)** | **`14` (exact)** | `15 <= d <= 18` |

---

## Three-Layer Verification Architecture & Replay Separation

1. **Layer 1 — Pure Lean 4.36.0 + Mathlib (`lean/`):**
   - `0 sorry`, `0 admit`, `0 native_decide`, `0 Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only (enforced under `python3 -O -B` with zero `assert` statements).
   - **12 structural theorems** + **60 explicit witness declarations** (**58 distinct matrix/support pairs**, automatically accounted in `lean/theorems_manifest.json`; the two duplicate pairs occur on BG2 `i_LS=2 (Z=320)` and `i_LS=7 (Z=240)` where `E[4]` and `C'(E[4])` share identical zero-punctured-support weight-8 witnesses).
   - Verified across **3 independent Lean kernel implementations in 4 runs**: `lake --wfail build LDPC5G` & `leanchecker --fresh -v LDPC5G` (official Lean 4.36.0 kernel), `nanoda_bin` (`6,430` decls, `0` errors), and `con-ron --verified` (`5,853` decls).
2. **Layer 2 — Independent Native & SAT/LRAT Lower-Bound Provers (`prover_a/`, `prover_b/`):**
   - **Prover A (`prover_a/ldpc_exact_prover.cpp`):** C++17 MRV branch-and-bound with complete superset continuation, thread-safe worker flags, completed-branch accounting, and strict CLI/output-stream error checks. Verified with Apple Clang 21 (`-O3`, ASan/UBSan, ThreadSanitizer) + upstream LLVM Clang 23.1.1 (`-O3`), **12/12 self-tests**, and **4/4 distinct-compiler bit-exact node & branch-vector matches**.
   - **Prover B1 (`prover_b/sat_lrat_prover.py`):** Tseitin 3-XOR + Sinz sequential-counter DIMACS CNF (rejecting duplicate/out-of-range `--subcols`, independently validating any SAT witness, resolving `cadical` and `lrat-check` from `PATH`) emitting **178/178 machine-checked LRAT UNSAT proofs** across 12 suites with a strict allowlist verdict grammar rejecting conflicting or unrecognized status lines (including `s SATISFIABLE`, `s UNKNOWN`, `s REJECTED`, `c NOT VERIFIED`) and recorded `cnf_sha256` & `lrat_sha256`.
   - **Prover B2 (`prover_b/independent_c99_prover.c`):** Independent C11 implementation of the same branch-and-bound scheme (64-bit bitset syndromes, lowest-bit branching, `<stdatomic.h>`, checked pthreads, complete superset continuation, explicit `subcols` serialization, **8/8 self-tests** under `-O3`, ASan/UBSan, and TSan), confirming **41/41 UNSAT lower bounds**; Prover B1 (CaDiCaL SAT + `lrat-check`) provides the algorithmically independent cross-check.
   - *Explicit Receipt Provenance (`results/`):* `89` native Prover A search receipts (`bg1_ls1_Z192_puncE4_w8.json` is pure UNSAT), `1` composite exact certificate (`bg1_ls1_Z192_puncE4_exact9.json`), `4` witness-only records (`bg1_ls1_Z384_E4_punc10_witness.json` + 3 attributed Kumar `GSI-R-0010` witnesses), `12` Prover B1 LRAT suites, and `41` Prover B2 C11 receipts.
   - *Explicit Coverage Scope:* On `S7` at `Z=192`, Prover B1 LRAT proves `d >= 9` (refuting `d=8`), while Prover A and Prover B2 prove exact `d=14`. Punctured `H'` lower bounds and BG2 `E[8]` lower bounds are certified by Prover A + Layer 3 (no B1/B2 receipt on `H'` or BG2 `E[8]`). See Table 5 in `paper/nr_ldpc_exact_dmin.pdf` for the complete inventory-derived matrix.
3. **Layer 3 — Zero-Assert Static Auditor, Live Replay Modes & Tamper Controls (`audit/verify_atlas.py`):**
   - Python **3.10+** stdlib only (required for `int.bit_count()`). Zero acceptance-critical `assert` statements — passes identically under `python3 -B` and `python3 -O -B`.
   - **Static mode (default):** verifies all 3 data SHA-256 hashes, `102/102` puncturing injectivity, exact `Z=3` MacWilliams, every stored witness across all 46/42 rows and at the requested target layer, strict RFC 8259 JSON parsing (rejecting duplicate keys and `NaN`/`Infinity`), closed top-level and nested receipt schemas (including exact 13-key `witness_audit`, UNSAT placeholders, typed provenance, finite nonnegative timings, and stored audit-summary reconciliation), distinct dual-compiler IDs, exact recomputed `nvars`/`nclauses`/`cnf_sha256` across all 178 LRAT branches, Lean toolchain + parsed declarations + content-resolved matrix tables validated against ETSI CSVs with independently recomputed distinct witness pairs from `Witnesses.lean` + `#print axioms` directives, and rejects **195/195** stdlib-only negative tamper controls (**201/201** with `lrat-check`, **207/207** with `lrat-check` + `cadical`), with separate successful positive controls preceding their corresponding live negative-control groups.
   - **Live replay modes (`--replay-native`, `--replay-lrat`):** static receipt inspection alone cannot prove that recorded UNSAT searches or LRAT proofs were executed. Under the documented default caps (`--replay-max-nodes 50000000`, `--replay-lrat-max-Z 96`), live replay validates **50/85** primary Prover A receipts (excluding the 4 LLVM 23 compiler duplicates), **24/41** Prover B2 receipts, and **3/12** LRAT suites (**59/178** branches) bit-exactly; passing `0` for either cap replays all receipts. The shipped `results/audit_final_receipt.json` records the static + `207/207` control run (`replay_native=false`, `replay_lrat=false`).

---

## Reproducibility & External Prerequisites

- **Layer 3 Static Audit:** Python **3.10+** (tested with Python `3.13.18`, stdlib only; `lrat-check` and `cadical` — tested with **CaDiCaL 3.1.1** — on `PATH` enable the 6 + 6 live subprocess tamper controls and `--replay-lrat`).
- **Prover A & Prover B2 (and `--replay-native`):** C++17 / C11 compiler (`clang++`/`clang` or `g++`/`gcc`, auto-detected with fallback, or prebuilt binaries passed via `--prover-a` / `--prover-b2`) with POSIX threads. Tested with Apple Clang `21.0.0` and upstream LLVM Clang `23.1.1`.
- **Layer 1 Lean Verification (`lean/verify_lean.sh`):** Standard Elan installation of Lean `v4.36.0` at `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0` (including `lake`, `lean`, `leanchecker`, `leanexport`, Mathlib cache, and Lean's upstream source file `src/lean/lake/Lake/CLI/Check.lean` used to extract primitive `leanexport` targets), plus `nanoda_bin` and `con-ron` on `PATH` for external kernel replay.
- **Deterministic PDF:** `tectonic` (tested with **Tectonic 0.17.0**) with `TZ=UTC SOURCE_DATE_EPOCH=1798156800`.

```bash
# 1. Verify SHA-256 manifest from repository root
shasum -a 256 -c MANIFEST.sha256

# 2. Layer 3 static audit & tamper suite (normal AND optimized Python 3.10+)
python3 -B audit/verify_atlas.py --root .
python3 -O -B audit/verify_atlas.py --root . --lrat-check lrat-check

# 3. Live replay of native UNSAT node vectors and SAT/LRAT proofs
python3 -O -B audit/verify_atlas.py --root . --lrat-check lrat-check \
  --replay-native --replay-max-nodes 50000000 \
  --replay-lrat --replay-lrat-max-Z 96

# 4. Build & self-test Prover A (-O3, ASan/UBSan, TSan)
clang++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror prover_a/ldpc_exact_prover.cpp -o /tmp/prover_a
/tmp/prover_a --selftest --data data
clang++ -O1 -g -fsanitize=address,undefined -std=c++17 -pthread -Wall -Wextra -Werror prover_a/ldpc_exact_prover.cpp -o /tmp/prover_a_asan
/tmp/prover_a_asan --selftest --data data
clang++ -O1 -g -fsanitize=thread -std=c++17 -pthread -Wall -Wextra -Werror prover_a/ldpc_exact_prover.cpp -o /tmp/prover_a_tsan
/tmp/prover_a_tsan --selftest --data data

# 5. Build & self-test Prover B2 (-O3, ASan/UBSan, TSan)
clang -O3 -std=c11 -pthread -Wall -Wextra -Werror prover_b/independent_c99_prover.c -o /tmp/prover_b2
/tmp/prover_b2 --selftest --data data
clang -O1 -g -fsanitize=address,undefined -std=c11 -pthread -Wall -Wextra -Werror prover_b/independent_c99_prover.c -o /tmp/prover_b2_asan
/tmp/prover_b2_asan --selftest --data data
clang -O1 -g -fsanitize=thread -std=c11 -pthread -Wall -Wextra -Werror prover_b/independent_c99_prover.c -o /tmp/prover_b2_tsan
/tmp/prover_b2_tsan --selftest --data data

# 6. Run 3-kernel / 4-run Lean 4.36.0 verification in a subshell (keeps cwd at repo root)
(cd lean && ./verify_lean.sh)

# 7. Deterministic PDF rebuild (bit-exact SHA-256)
TZ=UTC SOURCE_DATE_EPOCH=1798156800 tectonic -X compile paper/nr_ldpc_exact_dmin.tex --outdir /tmp
```

---

## AI-Assisted Research & Verification Disclosure

This work was conducted by Anders Houlberg (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow powered by commercial frontier language models from Google, OpenAI, and Anthropic, covering literature analysis, search-heuristic engineering, Lean 4 formalization, code synthesis, and independent multi-model adversarial review. Within the explicit per-instance coverage matrix of this release (Table 5 of the manuscript), structural theorems and explicit codeword witnesses are formally checked in Lean 4 across three independent kernel implementations; unpunctured BG1 E[4] (all eight Z_max plus Z in {48, 96, 192}), BG1 S_7, BG1 E[6] (Z=384), and BG2 E[4, 6, 7] lower-bound exclusions are independently cross-checked across multiple deterministic provers (including machine-checked LRAT proofs where listed in Table 5); small-lift BG1 E[4] and C'(E[4]) (Z in {3, 6, 12, 24}), punctured H', and BG2 E[8] lower-bound exclusions are certified by our deterministic C++17 solver and Layer 3 auditor (supplemented by Z=3 MacWilliams enumeration and native self-tests); and the Z=24 cyclic-orbit enumeration is independently reproduced computationally. The human author takes full responsibility for the release.
