module

public import LDPC5G.Theorems

@[expose] public section

/-!
# Kernel-Verified Codeword Witnesses for 3GPP TS 38.212 (V17.3.0) BG1 & BG2

Every witness below is verified directly by the Lean 4.36.0 kernel (zero `sorry`,
zero `native_decide`, zero `Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
against the exact official ETSI TS 138 212 V17.3.0 shift tables over `ZMod 2`.
-/

namespace LDPC5G.Witnesses

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 1`, first 4 rows. -/
def tbl_bg1_ls1_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 307), (1, 19), (2, 50), (3, 369), (5, 181), (6, 216), (9, 317), (10, 288), (11, 109), (12, 17), (13, 357), (15, 215), (16, 106), (18, 242), (19, 180), (20, 330), (21, 346), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 76), (2, 76), (3, 73), (4, 288), (5, 144), (7, 331), (8, 331), (9, 178), (11, 295), (12, 342), (14, 217), (15, 99), (16, 354), (17, 114), (19, 331), (21, 112), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 205), (1, 250), (2, 328), (4, 332), (5, 256), (6, 161), (7, 267), (8, 160), (9, 63), (10, 129), (13, 200), (14, 88), (15, 53), (17, 131), (18, 240), (19, 205), (20, 13), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 276), (1, 87), (3, 0), (4, 275), (6, 199), (7, 153), (8, 56), (10, 132), (11, 305), (12, 231), (13, 341), (14, 212), (16, 304), (17, 300), (18, 271), (20, 39), (21, 357), (22, 1), (25, 0)]

/-- BG1 i_LS=1 Z=384 C(E[4],384) exact minimum-weight codeword (wt=11, punc=11). -/
def supp_bg1_ls1_Z384_E4_wt11 : List (Nat × Nat) :=
  [(5, 0), (6, 188), (8, 187), (10, 260), (12, 220), (22, 262), (23, 261), (24, 261), (25, 128), (25, 131), (25, 261)]

theorem bg1_ls1_Z384_E4_wt11 :
    let H := qcFromTable (m := 4) (n := 26) (Z := 384) tbl_bg1_ls1_E4
    let c := ofSupport 26 384 supp_bg1_ls1_Z384_E4_wt11
    IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 11 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z384_E4_wt11 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 384) supp_bg1_ls1_Z384_E4_wt11 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 384) supp_bg1_ls1_Z384_E4_wt11 (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 1`, first 5 rows. -/
def tbl_bg1_ls1_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 307), (1, 19), (2, 50), (3, 369), (5, 181), (6, 216), (9, 317), (10, 288), (11, 109), (12, 17), (13, 357), (15, 215), (16, 106), (18, 242), (19, 180), (20, 330), (21, 346), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 76), (2, 76), (3, 73), (4, 288), (5, 144), (7, 331), (8, 331), (9, 178), (11, 295), (12, 342), (14, 217), (15, 99), (16, 354), (17, 114), (19, 331), (21, 112), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 205), (1, 250), (2, 328), (4, 332), (5, 256), (6, 161), (7, 267), (8, 160), (9, 63), (10, 129), (13, 200), (14, 88), (15, 53), (17, 131), (18, 240), (19, 205), (20, 13), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 276), (1, 87), (3, 0), (4, 275), (6, 199), (7, 153), (8, 56), (10, 132), (11, 305), (12, 231), (13, 341), (14, 212), (16, 304), (17, 300), (18, 271), (20, 39), (21, 357), (22, 1), (25, 0)]
  | ⟨4, _⟩ => [(0, 332), (1, 181), (26, 0)]

/-- BG1 i_LS=1 Z=384 C(E[5],384) exact minimum-weight codeword (wt=11, punc=11). -/
def supp_bg1_ls1_Z384_E5_wt11 : List (Nat × Nat) :=
  [(5, 0), (6, 188), (8, 187), (10, 260), (12, 220), (22, 262), (23, 261), (24, 261), (25, 128), (25, 131), (25, 261)]

theorem bg1_ls1_Z384_E5_wt11 :
    let H := qcFromTable (m := 5) (n := 27) (Z := 384) tbl_bg1_ls1_E5
    let c := ofSupport 27 384 supp_bg1_ls1_Z384_E5_wt11
    IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 11 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E5 (by decide) supp_bg1_ls1_Z384_E5_wt11 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 27) (Z := 384) supp_bg1_ls1_Z384_E5_wt11 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 27) (Z := 384) supp_bg1_ls1_Z384_E5_wt11 (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 1`, first 6 rows. -/
def tbl_bg1_ls1_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 307), (1, 19), (2, 50), (3, 369), (5, 181), (6, 216), (9, 317), (10, 288), (11, 109), (12, 17), (13, 357), (15, 215), (16, 106), (18, 242), (19, 180), (20, 330), (21, 346), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 76), (2, 76), (3, 73), (4, 288), (5, 144), (7, 331), (8, 331), (9, 178), (11, 295), (12, 342), (14, 217), (15, 99), (16, 354), (17, 114), (19, 331), (21, 112), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 205), (1, 250), (2, 328), (4, 332), (5, 256), (6, 161), (7, 267), (8, 160), (9, 63), (10, 129), (13, 200), (14, 88), (15, 53), (17, 131), (18, 240), (19, 205), (20, 13), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 276), (1, 87), (3, 0), (4, 275), (6, 199), (7, 153), (8, 56), (10, 132), (11, 305), (12, 231), (13, 341), (14, 212), (16, 304), (17, 300), (18, 271), (20, 39), (21, 357), (22, 1), (25, 0)]
  | ⟨4, _⟩ => [(0, 332), (1, 181), (26, 0)]
  | ⟨5, _⟩ => [(0, 195), (1, 14), (3, 115), (12, 166), (16, 241), (21, 51), (22, 157), (27, 0)]

/-- BG1 i_LS=1 Z=384 C(E[6],384) / SDA-OCT [9984,8448] codeword (wt=13, punc=13, shatters UB 14). -/
def supp_bg1_ls1_Z384_E6_wt13 : List (Nat × Nat) :=
  [(5, 0), (6, 188), (8, 187), (10, 260), (12, 220), (22, 262), (23, 261), (24, 261), (25, 128), (25, 131), (25, 261), (27, 54), (27, 105)]

theorem bg1_ls1_Z384_E6_wt13 :
    let H := qcFromTable (m := 6) (n := 28) (Z := 384) tbl_bg1_ls1_E6
    let c := ofSupport 28 384 supp_bg1_ls1_Z384_E6_wt13
    IsCodeword H (by decide) c ∧ hammingWeight c = 13 ∧ puncWeight c = 13 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E6 (by decide) supp_bg1_ls1_Z384_E6_wt13 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 28) (Z := 384) supp_bg1_ls1_Z384_E6_wt13 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 28) (Z := 384) supp_bg1_ls1_Z384_E6_wt13 (by decide)).trans rfl

/-- BG1 i_LS=1 Z=384 C'(E[4],384) codeword with wt=11 and punctured weight 10 (shatters UB 14 -> 10). -/
def supp_bg1_ls1_Z384_E4_punc10 : List (Nat × Nat) :=
  [(1, 0), (4, 245), (9, 197), (11, 373), (12, 36), (12, 299), (20, 228), (21, 327), (23, 19), (24, 215), (25, 297)]

theorem bg1_ls1_Z384_E4_punc10 :
    let H := qcFromTable (m := 4) (n := 26) (Z := 384) tbl_bg1_ls1_E4
    let c := ofSupport 26 384 supp_bg1_ls1_Z384_E4_punc10
    IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 10 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z384_E4_punc10 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 384) supp_bg1_ls1_Z384_E4_punc10 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 384) supp_bg1_ls1_Z384_E4_punc10 (by decide)).trans rfl

/-- BG1 i_LS=1 Z=384 C'(E[5],384) codeword with wt=12 and punctured weight 11. -/
def supp_bg1_ls1_Z384_E5_punc11 : List (Nat × Nat) :=
  [(1, 0), (4, 245), (9, 197), (11, 373), (12, 36), (12, 299), (20, 228), (21, 327), (23, 19), (24, 215), (25, 297), (26, 203)]

theorem bg1_ls1_Z384_E5_punc11 :
    let H := qcFromTable (m := 5) (n := 27) (Z := 384) tbl_bg1_ls1_E5
    let c := ofSupport 27 384 supp_bg1_ls1_Z384_E5_punc11
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 11 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E5 (by decide) supp_bg1_ls1_Z384_E5_punc11 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 27) (Z := 384) supp_bg1_ls1_Z384_E5_punc11 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 27) (Z := 384) supp_bg1_ls1_Z384_E5_punc11 (by decide)).trans rfl

/-- BG1 i_LS=1 Z=192 C(E[4],192) exact minimum-weight codeword (wt=10). -/
def supp_bg1_ls1_Z192_E4_wt10 : List (Nat × Nat) :=
  [(5, 0), (8, 187), (13, 176), (15, 29), (17, 44), (20, 144), (25, 27), (25, 105), (25, 128), (25, 131)]

theorem bg1_ls1_Z192_E4_wt10 :
    let H := qcFromTable (m := 4) (n := 26) (Z := 192) tbl_bg1_ls1_E4
    let c := ofSupport 26 192 supp_bg1_ls1_Z192_E4_wt10
    IsCodeword H (by decide) c ∧ hammingWeight c = 10 ∧ puncWeight c = 10 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z192_E4_wt10 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 192) supp_bg1_ls1_Z192_E4_wt10 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 192) supp_bg1_ls1_Z192_E4_wt10 (by decide)).trans rfl

/-- BG1 i_LS=1 Z=192 C(E[6],192) exact minimum-weight codeword (wt=10). -/
def supp_bg1_ls1_Z192_E6_wt10 : List (Nat × Nat) :=
  [(5, 0), (8, 187), (13, 176), (15, 29), (17, 44), (20, 144), (25, 27), (25, 105), (25, 128), (25, 131)]

theorem bg1_ls1_Z192_E6_wt10 :
    let H := qcFromTable (m := 6) (n := 28) (Z := 192) tbl_bg1_ls1_E6
    let c := ofSupport 28 192 supp_bg1_ls1_Z192_E6_wt10
    IsCodeword H (by decide) c ∧ hammingWeight c = 10 ∧ puncWeight c = 10 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E6 (by decide) supp_bg1_ls1_Z192_E6_wt10 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 28) (Z := 192) supp_bg1_ls1_Z192_E6_wt10 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 28) (Z := 192) supp_bg1_ls1_Z192_E6_wt10 (by decide)).trans rfl

/-- BG1 i_LS=1 Z=192 C'(E[4],192) exact minimum-weight punctured codeword (wt=10, punc=9). -/
def supp_bg1_ls1_Z192_puncE4_wt9 : List (Nat × Nat) :=
  [(1, 0), (7, 81), (20, 144), (21, 93), (23, 6), (23, 131), (23, 173), (24, 6), (24, 131), (24, 134)]

theorem bg1_ls1_Z192_puncE4_wt9 :
    let H := qcFromTable (m := 4) (n := 26) (Z := 192) tbl_bg1_ls1_E4
    let c := ofSupport 26 192 supp_bg1_ls1_Z192_puncE4_wt9
    IsCodeword H (by decide) c ∧ hammingWeight c = 10 ∧ puncWeight c = 9 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z192_puncE4_wt9 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 192) supp_bg1_ls1_Z192_puncE4_wt9 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 192) supp_bg1_ls1_Z192_puncE4_wt9 (by decide)).trans rfl

/-- Erratum 2 witness: BG1 i_LS=1 Z=48 C'(E[4],48) has punctured weight 5 (refuting published claim d'=6). -/
def supp_bg1_ls1_Z48_puncE4_wt5_erratum2 : List (Nat × Nat) :=
  [(1, 13), (4, 0), (6, 20), (7, 31), (11, 7), (16, 6)]

theorem bg1_ls1_Z48_puncE4_wt5_erratum2 :
    let H := qcFromTable (m := 4) (n := 26) (Z := 48) tbl_bg1_ls1_E4
    let c := ofSupport 26 48 supp_bg1_ls1_Z48_puncE4_wt5_erratum2
    IsCodeword H (by decide) c ∧ hammingWeight c = 6 ∧ puncWeight c = 5 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z48_puncE4_wt5_erratum2 (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 48) supp_bg1_ls1_Z48_puncE4_wt5_erratum2 (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 48) supp_bg1_ls1_Z48_puncE4_wt5_erratum2 (by decide)).trans rfl

/-- Erratum 1 witness: BG1 i_LS=1 S7 subcode at Z=48 exact minimum-weight codeword. -/
def supp_bg1_ls1_Z48_S7_exact : List (Nat × Nat) :=
  [(4, 0), (7, 17), (8, 16), (14, 47), (17, 25), (17, 39), (24, 0), (24, 7)]

theorem bg1_ls1_Z48_S7_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 48) tbl_bg1_ls1_E4
    let c := ofSupport 26 48 supp_bg1_ls1_Z48_S7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z48_S7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 48) supp_bg1_ls1_Z48_S7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 48) supp_bg1_ls1_Z48_S7_exact (by decide)).trans rfl

/-- Erratum 1 witness: BG1 i_LS=1 S7 subcode at Z=192 exact minimum-weight codeword. -/
def supp_bg1_ls1_Z192_S7_exact : List (Nat × Nat) :=
  [(14, 0), (14, 6), (14, 175), (17, 26), (17, 89), (17, 94), (24, 104), (24, 150), (24, 172), (24, 173), (25, 110), (25, 155), (25, 172), (25, 173)]

theorem bg1_ls1_Z192_S7_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 192) tbl_bg1_ls1_E4
    let c := ofSupport 26 192 supp_bg1_ls1_Z192_S7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z192_S7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 192) supp_bg1_ls1_Z192_S7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 192) supp_bg1_ls1_Z192_S7_exact (by decide)).trans rfl

/-- Erratum 1 witness: BG1 i_LS=1 S7 subcode at Z=384 exact minimum-weight codeword. -/
def supp_bg1_ls1_Z384_S7_exact : List (Nat × Nat) :=
  [(14, 0), (14, 198), (14, 367), (17, 26), (17, 281), (17, 286), (24, 150), (24, 172), (24, 296), (24, 365), (25, 110), (25, 155), (25, 172), (25, 365)]

theorem bg1_ls1_Z384_S7_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 384) tbl_bg1_ls1_E4
    let c := ofSupport 26 384 supp_bg1_ls1_Z384_S7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg1_ls1_E4 (by decide) supp_bg1_ls1_Z384_S7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 384) supp_bg1_ls1_Z384_S7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 384) supp_bg1_ls1_Z384_S7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 0`, first 4 rows. -/
def tbl_bg1_ls0_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 250), (1, 69), (2, 226), (3, 159), (5, 100), (6, 10), (9, 59), (10, 229), (11, 110), (12, 191), (13, 9), (15, 195), (16, 23), (18, 190), (19, 35), (20, 239), (21, 31), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 2), (2, 239), (3, 117), (4, 124), (5, 71), (7, 222), (8, 104), (9, 173), (11, 220), (12, 102), (14, 109), (15, 132), (16, 142), (17, 155), (19, 255), (21, 28), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 106), (1, 111), (2, 185), (4, 63), (5, 117), (6, 93), (7, 229), (8, 177), (9, 95), (10, 39), (13, 142), (14, 225), (15, 225), (17, 245), (18, 205), (19, 251), (20, 117), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 121), (1, 89), (3, 84), (4, 20), (6, 150), (7, 131), (8, 243), (10, 136), (11, 86), (12, 246), (13, 219), (14, 211), (16, 240), (17, 76), (18, 244), (20, 144), (21, 12), (22, 1), (25, 0)]

/-- BG1 i_LS=0 Z=256 C(E[4],256) exact minimum-weight codeword. -/
def supp_bg1_ls0_Z256_E4_exact : List (Nat × Nat) :=
  [(6, 0), (7, 212), (9, 2), (12, 71), (14, 194), (15, 75), (23, 199), (23, 246), (24, 225), (25, 106), (25, 239)]

theorem bg1_ls0_Z256_E4_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 256) tbl_bg1_ls0_E4
    let c := ofSupport 26 256 supp_bg1_ls0_Z256_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 11 := by
  refine ⟨sparse_check_sound tbl_bg1_ls0_E4 (by decide) supp_bg1_ls0_Z256_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 256) supp_bg1_ls0_Z256_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 256) supp_bg1_ls0_Z256_E4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 3`, first 4 rows. -/
def tbl_bg1_ls3_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 223), (1, 16), (2, 94), (3, 91), (5, 74), (6, 10), (9, 0), (10, 205), (11, 216), (12, 21), (13, 215), (15, 14), (16, 70), (18, 141), (19, 198), (20, 104), (21, 81), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 141), (2, 45), (3, 151), (4, 46), (5, 119), (7, 157), (8, 133), (9, 87), (11, 206), (12, 93), (14, 79), (15, 9), (16, 118), (17, 194), (19, 31), (21, 187), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 207), (1, 203), (2, 31), (4, 176), (5, 180), (6, 186), (7, 95), (8, 153), (9, 177), (10, 70), (13, 77), (14, 214), (15, 77), (17, 198), (18, 117), (19, 223), (20, 90), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 201), (1, 18), (3, 165), (4, 5), (6, 45), (7, 142), (8, 16), (10, 34), (11, 155), (12, 213), (13, 147), (14, 69), (16, 96), (17, 74), (18, 99), (20, 30), (21, 158), (22, 1), (25, 0)]

/-- BG1 i_LS=3 Z=224 C(E[4],224) exact minimum-weight codeword. -/
def supp_bg1_ls3_Z224_E4_exact : List (Nat × Nat) :=
  [(3, 0), (20, 163), (23, 59), (23, 133), (24, 59), (24, 73), (24, 133), (25, 59), (25, 133)]

theorem bg1_ls3_Z224_E4_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 224) tbl_bg1_ls3_E4
    let c := ofSupport 26 224 supp_bg1_ls3_Z224_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 9 ∧ puncWeight c = 9 := by
  refine ⟨sparse_check_sound tbl_bg1_ls3_E4 (by decide) supp_bg1_ls3_Z224_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 224) supp_bg1_ls3_Z224_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 224) supp_bg1_ls3_Z224_E4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 4`, first 4 rows. -/
def tbl_bg1_ls4_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 211), (1, 198), (2, 188), (3, 186), (5, 219), (6, 4), (9, 29), (10, 144), (11, 116), (12, 216), (13, 115), (15, 233), (16, 144), (18, 95), (19, 216), (20, 73), (21, 261), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 179), (2, 162), (3, 223), (4, 256), (5, 160), (7, 76), (8, 202), (9, 117), (11, 109), (12, 15), (14, 72), (15, 152), (16, 158), (17, 147), (19, 156), (21, 119), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 258), (1, 167), (2, 220), (4, 133), (5, 243), (6, 202), (7, 218), (8, 63), (9, 0), (10, 3), (13, 74), (14, 229), (15, 0), (17, 216), (18, 269), (19, 200), (20, 234), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 187), (1, 145), (3, 166), (4, 108), (6, 82), (7, 132), (8, 197), (10, 41), (11, 162), (12, 57), (13, 36), (14, 115), (16, 242), (17, 165), (18, 0), (20, 113), (21, 108), (22, 1), (25, 0)]

/-- BG1 i_LS=4 Z=288 C(E[4],288) exact minimum-weight codeword. -/
def supp_bg1_ls4_Z288_E4_exact : List (Nat × Nat) :=
  [(1, 0), (7, 73), (10, 131), (11, 103), (14, 69), (20, 67), (23, 90), (23, 282), (24, 90), (25, 90), (25, 143)]

theorem bg1_ls4_Z288_E4_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 288) tbl_bg1_ls4_E4
    let c := ofSupport 26 288 supp_bg1_ls4_Z288_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 10 := by
  refine ⟨sparse_check_sound tbl_bg1_ls4_E4 (by decide) supp_bg1_ls4_Z288_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 288) supp_bg1_ls4_Z288_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 288) supp_bg1_ls4_Z288_E4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 5`, first 4 rows. -/
def tbl_bg1_ls5_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 294), (1, 118), (2, 167), (3, 330), (5, 207), (6, 165), (9, 243), (10, 250), (11, 1), (12, 339), (13, 201), (15, 53), (16, 347), (18, 304), (19, 167), (20, 47), (21, 188), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 77), (2, 225), (3, 96), (4, 338), (5, 268), (7, 112), (8, 302), (9, 50), (11, 167), (12, 253), (14, 334), (15, 242), (16, 257), (17, 133), (19, 9), (21, 302), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 226), (1, 35), (2, 213), (4, 302), (5, 111), (6, 265), (7, 128), (8, 237), (9, 294), (10, 127), (13, 110), (14, 286), (15, 125), (17, 131), (18, 163), (19, 210), (20, 7), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 97), (1, 94), (3, 49), (4, 279), (6, 139), (7, 166), (8, 91), (10, 106), (11, 246), (12, 345), (13, 269), (14, 185), (16, 249), (17, 215), (18, 143), (20, 121), (21, 121), (22, 1), (25, 0)]

/-- BG1 i_LS=5 Z=352 C(E[4],352) exact minimum-weight codeword. -/
def supp_bg1_ls5_Z352_E4_exact : List (Nat × Nat) :=
  [(11, 0), (20, 46), (21, 227), (22, 185), (23, 39), (23, 184), (24, 39), (24, 184), (24, 277), (25, 184), (25, 277)]

theorem bg1_ls5_Z352_E4_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 352) tbl_bg1_ls5_E4
    let c := ofSupport 26 352 supp_bg1_ls5_Z352_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 11 ∧ puncWeight c = 11 := by
  refine ⟨sparse_check_sound tbl_bg1_ls5_E4 (by decide) supp_bg1_ls5_Z352_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 352) supp_bg1_ls5_Z352_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 352) supp_bg1_ls5_Z352_E4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 6`, first 4 rows. -/
def tbl_bg1_ls6_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (15, 0), (16, 0), (18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0)]
  | ⟨1, _⟩ => [(0, 22), (2, 11), (3, 124), (4, 0), (5, 10), (7, 0), (8, 0), (9, 2), (11, 16), (12, 60), (14, 0), (15, 6), (16, 30), (17, 0), (19, 168), (21, 31), (22, 105), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 132), (1, 37), (2, 21), (4, 180), (5, 4), (6, 149), (7, 48), (8, 38), (9, 122), (10, 195), (13, 155), (14, 28), (15, 85), (17, 47), (18, 179), (19, 42), (20, 66), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 4), (1, 6), (3, 33), (4, 113), (6, 49), (7, 21), (8, 6), (10, 151), (11, 83), (12, 154), (13, 87), (14, 5), (16, 92), (17, 173), (18, 120), (20, 2), (21, 142), (22, 0), (25, 0)]

/-- BG1 i_LS=6 Z=208 C(E[4],208) exact minimum-weight codeword. -/
def supp_bg1_ls6_Z208_E4_exact : List (Nat × Nat) :=
  [(1, 0), (4, 107), (4, 199), (6, 0), (7, 107), (13, 106), (14, 199), (18, 106), (25, 19), (25, 159)]

theorem bg1_ls6_Z208_E4_exact :
    let H := qcFromTable (m := 4) (n := 26) (Z := 208) tbl_bg1_ls6_E4
    let c := ofSupport 26 208 supp_bg1_ls6_Z208_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 10 ∧ puncWeight c = 9 := by
  refine ⟨sparse_check_sound tbl_bg1_ls6_E4 (by decide) supp_bg1_ls6_Z208_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 26) (Z := 208) supp_bg1_ls6_Z208_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 26) (Z := 208) supp_bg1_ls6_Z208_E4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 2`, first 6 rows. -/
def tbl_bg1_ls2_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 73), (1, 15), (2, 103), (3, 49), (5, 240), (6, 39), (9, 15), (10, 162), (11, 215), (12, 164), (13, 133), (15, 298), (16, 110), (18, 113), (19, 16), (20, 189), (21, 32), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 303), (2, 294), (3, 27), (4, 261), (5, 161), (7, 133), (8, 4), (9, 80), (11, 129), (12, 300), (14, 76), (15, 266), (16, 72), (17, 83), (19, 260), (21, 301), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 68), (1, 7), (2, 80), (4, 280), (5, 38), (6, 227), (7, 202), (8, 200), (9, 71), (10, 106), (13, 295), (14, 283), (15, 301), (17, 184), (18, 246), (19, 230), (20, 276), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 220), (1, 208), (3, 30), (4, 197), (6, 61), (7, 175), (8, 79), (10, 281), (11, 303), (12, 253), (13, 164), (14, 53), (16, 44), (17, 28), (18, 77), (20, 319), (21, 68), (22, 1), (25, 0)]
  | ⟨4, _⟩ => [(0, 233), (1, 205), (26, 0)]
  | ⟨5, _⟩ => [(0, 83), (1, 292), (3, 50), (12, 318), (16, 201), (21, 267), (22, 279), (27, 0)]

/-- BG1 i_LS=2 Z=320 C(E[6],320) witness (wt4=wt5=wt6=12; witness attributed to K. Kumar, GSI-R-0010, Nov. 16, 2026). -/
def supp_bg1_ls2_Z320_E6_wt12_gsi : List (Nat × Nat) :=
  [(2, 0), (7, 185), (14, 102), (14, 293), (15, 30), (17, 167), (23, 52), (23, 217), (25, 10), (25, 49), (25, 139), (25, 240)]

theorem bg1_ls2_Z320_E6_wt12_gsi :
    let H := qcFromTable (m := 6) (n := 28) (Z := 320) tbl_bg1_ls2_E6
    let c := ofSupport 28 320 supp_bg1_ls2_Z320_E6_wt12_gsi
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg1_ls2_E6 (by decide) supp_bg1_ls2_Z320_E6_wt12_gsi (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 28) (Z := 320) supp_bg1_ls2_Z320_E6_wt12_gsi (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 28) (Z := 320) supp_bg1_ls2_Z320_E6_wt12_gsi (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 6`, first 6 rows. -/
def tbl_bg1_ls6_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (15, 0), (16, 0), (18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0)]
  | ⟨1, _⟩ => [(0, 22), (2, 11), (3, 124), (4, 0), (5, 10), (7, 0), (8, 0), (9, 2), (11, 16), (12, 60), (14, 0), (15, 6), (16, 30), (17, 0), (19, 168), (21, 31), (22, 105), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 132), (1, 37), (2, 21), (4, 180), (5, 4), (6, 149), (7, 48), (8, 38), (9, 122), (10, 195), (13, 155), (14, 28), (15, 85), (17, 47), (18, 179), (19, 42), (20, 66), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 4), (1, 6), (3, 33), (4, 113), (6, 49), (7, 21), (8, 6), (10, 151), (11, 83), (12, 154), (13, 87), (14, 5), (16, 92), (17, 173), (18, 120), (20, 2), (21, 142), (22, 0), (25, 0)]
  | ⟨4, _⟩ => [(0, 24), (1, 204), (26, 0)]
  | ⟨5, _⟩ => [(0, 185), (1, 100), (3, 24), (12, 65), (16, 207), (21, 161), (22, 72), (27, 0)]

/-- BG1 i_LS=6 Z=208 C(E[6],208) witness (wt4=wt5=wt6=10; witness attributed to K. Kumar, GSI-R-0010, Nov. 16, 2026). -/
def supp_bg1_ls6_Z208_E6_wt10_gsi : List (Nat × Nat) :=
  [(6, 0), (6, 164), (7, 136), (9, 2), (10, 2), (14, 164), (23, 0), (23, 164), (24, 136), (25, 59)]

theorem bg1_ls6_Z208_E6_wt10_gsi :
    let H := qcFromTable (m := 6) (n := 28) (Z := 208) tbl_bg1_ls6_E6
    let c := ofSupport 28 208 supp_bg1_ls6_Z208_E6_wt10_gsi
    IsCodeword H (by decide) c ∧ hammingWeight c = 10 ∧ puncWeight c = 10 := by
  refine ⟨sparse_check_sound tbl_bg1_ls6_E6 (by decide) supp_bg1_ls6_Z208_E6_wt10_gsi (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 28) (Z := 208) supp_bg1_ls6_Z208_E6_wt10_gsi (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 28) (Z := 208) supp_bg1_ls6_Z208_E6_wt10_gsi (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG1, lifting set `i_LS = 7`, first 6 rows. -/
def tbl_bg1_ls7_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 135), (1, 227), (2, 126), (3, 134), (5, 84), (6, 83), (9, 53), (10, 225), (11, 205), (12, 128), (13, 75), (15, 135), (16, 217), (18, 220), (19, 90), (20, 105), (21, 137), (22, 1), (23, 0)]
  | ⟨1, _⟩ => [(0, 96), (2, 236), (3, 136), (4, 221), (5, 128), (7, 92), (8, 172), (9, 56), (11, 11), (12, 189), (14, 95), (15, 85), (16, 153), (17, 87), (19, 163), (21, 216), (22, 0), (23, 0), (24, 0)]
  | ⟨2, _⟩ => [(0, 189), (1, 4), (2, 225), (4, 151), (5, 236), (6, 117), (7, 179), (8, 92), (9, 24), (10, 68), (13, 6), (14, 101), (15, 33), (17, 96), (18, 125), (19, 67), (20, 230), (24, 0), (25, 0)]
  | ⟨3, _⟩ => [(0, 128), (1, 23), (3, 162), (4, 220), (6, 43), (7, 186), (8, 96), (10, 1), (11, 216), (12, 22), (13, 24), (14, 167), (16, 200), (17, 32), (18, 235), (20, 172), (21, 219), (22, 1), (25, 0)]
  | ⟨4, _⟩ => [(0, 64), (1, 211), (26, 0)]
  | ⟨5, _⟩ => [(0, 2), (1, 171), (3, 47), (12, 143), (16, 210), (21, 180), (22, 180), (27, 0)]

/-- BG1 i_LS=7 Z=240 C(E[6],240) witness (wt4=wt5=wt6=12; witness attributed to K. Kumar, GSI-R-0010, Nov. 16, 2026). -/
def supp_bg1_ls7_Z240_E6_wt12_gsi : List (Nat × Nat) :=
  [(2, 0), (10, 171), (10, 238), (11, 79), (13, 21), (17, 100), (23, 13), (24, 4), (24, 68), (25, 68), (25, 103), (25, 170)]

theorem bg1_ls7_Z240_E6_wt12_gsi :
    let H := qcFromTable (m := 6) (n := 28) (Z := 240) tbl_bg1_ls7_E6
    let c := ofSupport 28 240 supp_bg1_ls7_Z240_E6_wt12_gsi
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg1_ls7_E6 (by decide) supp_bg1_ls7_Z240_E6_wt12_gsi (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 28) (Z := 240) supp_bg1_ls7_Z240_E6_wt12_gsi (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 28) (Z := 240) supp_bg1_ls7_Z240_E6_wt12_gsi (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 0`, first 4 rows. -/
def tbl_bg2_ls0_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 9), (1, 117), (2, 204), (3, 26), (6, 189), (9, 205), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 167), (3, 166), (4, 253), (5, 125), (6, 226), (7, 156), (8, 224), (9, 252), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 81), (1, 114), (3, 44), (4, 52), (8, 240), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 8), (2, 58), (4, 158), (5, 104), (6, 209), (7, 54), (8, 18), (9, 128), (10, 0), (13, 0)]

/-- BG2 (URLLC) i_LS=0 Z=256 E4 exact minimum-weight codeword. -/
def supp_bg2_ls0_Z256_E4_exact : List (Nat × Nat) :=
  [(1, 0), (2, 87), (5, 11), (6, 116), (7, 46), (7, 83), (11, 183), (12, 142)]

theorem bg2_ls0_Z256_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 256) tbl_bg2_ls0_E4
    let c := ofSupport 14 256 supp_bg2_ls0_Z256_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 7 := by
  refine ⟨sparse_check_sound tbl_bg2_ls0_E4 (by decide) supp_bg2_ls0_Z256_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 256) supp_bg2_ls0_Z256_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 256) supp_bg2_ls0_Z256_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=0 Z=256 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls0_Z256_puncE4_exact : List (Nat × Nat) :=
  [(1, 169), (2, 0), (5, 9), (5, 46), (6, 110), (7, 211), (11, 177), (12, 55)]

theorem bg2_ls0_Z256_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 256) tbl_bg2_ls0_E4
    let c := ofSupport 14 256 supp_bg2_ls0_Z256_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 7 := by
  refine ⟨sparse_check_sound tbl_bg2_ls0_E4 (by decide) supp_bg2_ls0_Z256_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 256) supp_bg2_ls0_Z256_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 256) supp_bg2_ls0_Z256_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 0`, first 5 rows. -/
def tbl_bg2_ls0_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 9), (1, 117), (2, 204), (3, 26), (6, 189), (9, 205), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 167), (3, 166), (4, 253), (5, 125), (6, 226), (7, 156), (8, 224), (9, 252), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 81), (1, 114), (3, 44), (4, 52), (8, 240), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 8), (2, 58), (4, 158), (5, 104), (6, 209), (7, 54), (8, 18), (9, 128), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 179), (1, 214), (11, 71), (14, 0)]

/-- BG2 (URLLC) i_LS=0 Z=256 E5 exact minimum-weight codeword. -/
def supp_bg2_ls0_Z256_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 102), (7, 31), (7, 52), (12, 152), (12, 233), (13, 152), (13, 233)]

theorem bg2_ls0_Z256_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 256) tbl_bg2_ls0_E5
    let c := ofSupport 15 256 supp_bg2_ls0_Z256_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls0_E5 (by decide) supp_bg2_ls0_Z256_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 256) supp_bg2_ls0_Z256_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 256) supp_bg2_ls0_Z256_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 0`, first 6 rows. -/
def tbl_bg2_ls0_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 9), (1, 117), (2, 204), (3, 26), (6, 189), (9, 205), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 167), (3, 166), (4, 253), (5, 125), (6, 226), (7, 156), (8, 224), (9, 252), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 81), (1, 114), (3, 44), (4, 52), (8, 240), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 8), (2, 58), (4, 158), (5, 104), (6, 209), (7, 54), (8, 18), (9, 128), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 179), (1, 214), (11, 71), (14, 0)]
  | ⟨5, _⟩ => [(0, 231), (1, 41), (5, 194), (7, 159), (11, 103), (15, 0)]

/-- BG2 (URLLC) i_LS=0 Z=256 E6 exact minimum-weight codeword. -/
def supp_bg2_ls0_Z256_E6_exact : List (Nat × Nat) :=
  [(5, 0), (5, 102), (7, 31), (7, 52), (12, 152), (12, 233), (13, 152), (13, 233), (15, 62), (15, 128), (15, 149), (15, 164)]

theorem bg2_ls0_Z256_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 256) tbl_bg2_ls0_E6
    let c := ofSupport 16 256 supp_bg2_ls0_Z256_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls0_E6 (by decide) supp_bg2_ls0_Z256_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 256) supp_bg2_ls0_Z256_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 256) supp_bg2_ls0_Z256_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 0`, first 7 rows. -/
def tbl_bg2_ls0_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 9), (1, 117), (2, 204), (3, 26), (6, 189), (9, 205), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 167), (3, 166), (4, 253), (5, 125), (6, 226), (7, 156), (8, 224), (9, 252), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 81), (1, 114), (3, 44), (4, 52), (8, 240), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 8), (2, 58), (4, 158), (5, 104), (6, 209), (7, 54), (8, 18), (9, 128), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 179), (1, 214), (11, 71), (14, 0)]
  | ⟨5, _⟩ => [(0, 231), (1, 41), (5, 194), (7, 159), (11, 103), (15, 0)]
  | ⟨6, _⟩ => [(0, 155), (5, 228), (7, 45), (9, 28), (11, 158), (16, 0)]

/-- BG2 (URLLC) i_LS=0 Z=256 E7 exact minimum-weight codeword. -/
def supp_bg2_ls0_Z256_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 16), (4, 222), (8, 82), (8, 188), (8, 243), (12, 3), (12, 114), (12, 220), (12, 225), (13, 98), (13, 114), (13, 170), (13, 225)]

theorem bg2_ls0_Z256_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 256) tbl_bg2_ls0_E7
    let c := ofSupport 17 256 supp_bg2_ls0_Z256_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls0_E7 (by decide) supp_bg2_ls0_Z256_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 256) supp_bg2_ls0_Z256_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 256) supp_bg2_ls0_Z256_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 1`, first 4 rows. -/
def tbl_bg2_ls1_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 174), (1, 97), (2, 166), (3, 66), (6, 71), (9, 172), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 27), (3, 36), (4, 48), (5, 92), (6, 31), (7, 187), (8, 185), (9, 3), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 25), (1, 114), (3, 117), (4, 110), (8, 114), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 136), (2, 175), (4, 113), (5, 72), (6, 123), (7, 118), (8, 28), (9, 186), (10, 0), (13, 0)]

/-- BG2 (URLLC) i_LS=1 Z=384 E4 exact minimum-weight codeword. -/
def supp_bg2_ls1_Z384_E4_exact : List (Nat × Nat) :=
  [(1, 0), (2, 10), (5, 291), (5, 320), (7, 90), (8, 0), (11, 228), (11, 287)]

theorem bg2_ls1_Z384_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 384) tbl_bg2_ls1_E4
    let c := ofSupport 14 384 supp_bg2_ls1_Z384_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 7 := by
  refine ⟨sparse_check_sound tbl_bg2_ls1_E4 (by decide) supp_bg2_ls1_Z384_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 384) supp_bg2_ls1_Z384_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 384) supp_bg2_ls1_Z384_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=1 Z=384 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls1_Z384_puncE4_exact : List (Nat × Nat) :=
  [(1, 113), (5, 0), (7, 95), (7, 203), (8, 113), (11, 16), (12, 312), (13, 312)]

theorem bg2_ls1_Z384_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 384) tbl_bg2_ls1_E4
    let c := ofSupport 14 384 supp_bg2_ls1_Z384_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 7 := by
  refine ⟨sparse_check_sound tbl_bg2_ls1_E4 (by decide) supp_bg2_ls1_Z384_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 384) supp_bg2_ls1_Z384_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 384) supp_bg2_ls1_Z384_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 1`, first 5 rows. -/
def tbl_bg2_ls1_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 174), (1, 97), (2, 166), (3, 66), (6, 71), (9, 172), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 27), (3, 36), (4, 48), (5, 92), (6, 31), (7, 187), (8, 185), (9, 3), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 25), (1, 114), (3, 117), (4, 110), (8, 114), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 136), (2, 175), (4, 113), (5, 72), (6, 123), (7, 118), (8, 28), (9, 186), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 72), (1, 74), (11, 29), (14, 0)]

/-- BG2 (URLLC) i_LS=1 Z=384 E5 exact minimum-weight codeword. -/
def supp_bg2_ls1_Z384_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 69), (7, 95), (7, 115), (12, 312), (12, 361), (13, 312), (13, 361)]

theorem bg2_ls1_Z384_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 384) tbl_bg2_ls1_E5
    let c := ofSupport 15 384 supp_bg2_ls1_Z384_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls1_E5 (by decide) supp_bg2_ls1_Z384_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 384) supp_bg2_ls1_Z384_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 384) supp_bg2_ls1_Z384_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 1`, first 6 rows. -/
def tbl_bg2_ls1_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 174), (1, 97), (2, 166), (3, 66), (6, 71), (9, 172), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 27), (3, 36), (4, 48), (5, 92), (6, 31), (7, 187), (8, 185), (9, 3), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 25), (1, 114), (3, 117), (4, 110), (8, 114), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 136), (2, 175), (4, 113), (5, 72), (6, 123), (7, 118), (8, 28), (9, 186), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 72), (1, 74), (11, 29), (14, 0)]
  | ⟨5, _⟩ => [(0, 10), (1, 44), (5, 121), (7, 80), (11, 48), (15, 0)]

/-- BG2 (URLLC) i_LS=1 Z=384 E6 exact minimum-weight codeword. -/
def supp_bg2_ls1_Z384_E6_exact : List (Nat × Nat) :=
  [(2, 0), (2, 255), (4, 188), (6, 289), (7, 196), (7, 327), (8, 194), (9, 261), (13, 78), (13, 80), (15, 116), (15, 247)]

theorem bg2_ls1_Z384_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 384) tbl_bg2_ls1_E6
    let c := ofSupport 16 384 supp_bg2_ls1_Z384_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls1_E6 (by decide) supp_bg2_ls1_Z384_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 384) supp_bg2_ls1_Z384_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 384) supp_bg2_ls1_Z384_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 1`, first 7 rows. -/
def tbl_bg2_ls1_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 174), (1, 97), (2, 166), (3, 66), (6, 71), (9, 172), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 27), (3, 36), (4, 48), (5, 92), (6, 31), (7, 187), (8, 185), (9, 3), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 25), (1, 114), (3, 117), (4, 110), (8, 114), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 136), (2, 175), (4, 113), (5, 72), (6, 123), (7, 118), (8, 28), (9, 186), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 72), (1, 74), (11, 29), (14, 0)]
  | ⟨5, _⟩ => [(0, 10), (1, 44), (5, 121), (7, 80), (11, 48), (15, 0)]
  | ⟨6, _⟩ => [(0, 129), (5, 92), (7, 100), (9, 49), (11, 184), (16, 0)]

/-- BG2 (URLLC) i_LS=1 Z=384 E7 exact minimum-weight codeword. -/
def supp_bg2_ls1_Z384_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 86), (4, 313), (8, 1), (8, 4), (8, 66), (12, 38), (12, 200), (12, 203), (12, 336), (13, 38), (13, 200), (13, 271), (13, 360)]

theorem bg2_ls1_Z384_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 384) tbl_bg2_ls1_E7
    let c := ofSupport 17 384 supp_bg2_ls1_Z384_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls1_E7 (by decide) supp_bg2_ls1_Z384_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 384) supp_bg2_ls1_Z384_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 384) supp_bg2_ls1_Z384_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 2`, first 4 rows. -/
def tbl_bg2_ls2_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (2, 0), (3, 0), (6, 0), (9, 0), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 137), (3, 124), (4, 0), (5, 0), (6, 88), (7, 0), (8, 0), (9, 55), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 20), (1, 94), (3, 99), (4, 9), (8, 108), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 38), (2, 15), (4, 102), (5, 146), (6, 12), (7, 57), (8, 53), (9, 46), (10, 0), (13, 0)]

/-- BG2 (URLLC) i_LS=2 Z=320 E4 exact minimum-weight codeword. -/
def supp_bg2_ls2_Z320_E4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 263), (7, 0), (7, 174), (12, 174), (12, 263), (13, 174), (13, 263)]

theorem bg2_ls2_Z320_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 320) tbl_bg2_ls2_E4
    let c := ofSupport 14 320 supp_bg2_ls2_Z320_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls2_E4 (by decide) supp_bg2_ls2_Z320_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 320) supp_bg2_ls2_Z320_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 320) supp_bg2_ls2_Z320_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=2 Z=320 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls2_Z320_puncE4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 263), (7, 0), (7, 174), (12, 174), (12, 263), (13, 174), (13, 263)]

theorem bg2_ls2_Z320_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 320) tbl_bg2_ls2_E4
    let c := ofSupport 14 320 supp_bg2_ls2_Z320_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls2_E4 (by decide) supp_bg2_ls2_Z320_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 320) supp_bg2_ls2_Z320_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 320) supp_bg2_ls2_Z320_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 2`, first 5 rows. -/
def tbl_bg2_ls2_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (2, 0), (3, 0), (6, 0), (9, 0), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 137), (3, 124), (4, 0), (5, 0), (6, 88), (7, 0), (8, 0), (9, 55), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 20), (1, 94), (3, 99), (4, 9), (8, 108), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 38), (2, 15), (4, 102), (5, 146), (6, 12), (7, 57), (8, 53), (9, 46), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 0), (1, 136), (11, 157), (14, 0)]

/-- BG2 (URLLC) i_LS=2 Z=320 E5 exact minimum-weight codeword. -/
def supp_bg2_ls2_Z320_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 263), (7, 0), (7, 174), (12, 174), (12, 263), (13, 174), (13, 263)]

theorem bg2_ls2_Z320_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 320) tbl_bg2_ls2_E5
    let c := ofSupport 15 320 supp_bg2_ls2_Z320_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls2_E5 (by decide) supp_bg2_ls2_Z320_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 320) supp_bg2_ls2_Z320_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 320) supp_bg2_ls2_Z320_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 2`, first 6 rows. -/
def tbl_bg2_ls2_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (2, 0), (3, 0), (6, 0), (9, 0), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 137), (3, 124), (4, 0), (5, 0), (6, 88), (7, 0), (8, 0), (9, 55), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 20), (1, 94), (3, 99), (4, 9), (8, 108), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 38), (2, 15), (4, 102), (5, 146), (6, 12), (7, 57), (8, 53), (9, 46), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 0), (1, 136), (11, 157), (14, 0)]
  | ⟨5, _⟩ => [(0, 0), (1, 131), (5, 142), (7, 141), (11, 64), (15, 0)]

/-- BG2 (URLLC) i_LS=2 Z=320 E6 exact minimum-weight codeword. -/
def supp_bg2_ls2_Z320_E6_exact : List (Nat × Nat) :=
  [(5, 0), (5, 263), (7, 0), (7, 174), (12, 174), (12, 263), (13, 174), (13, 263), (15, 33), (15, 121), (15, 178), (15, 179)]

theorem bg2_ls2_Z320_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 320) tbl_bg2_ls2_E6
    let c := ofSupport 16 320 supp_bg2_ls2_Z320_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls2_E6 (by decide) supp_bg2_ls2_Z320_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 320) supp_bg2_ls2_Z320_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 320) supp_bg2_ls2_Z320_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 2`, first 7 rows. -/
def tbl_bg2_ls2_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (2, 0), (3, 0), (6, 0), (9, 0), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 137), (3, 124), (4, 0), (5, 0), (6, 88), (7, 0), (8, 0), (9, 55), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 20), (1, 94), (3, 99), (4, 9), (8, 108), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 38), (2, 15), (4, 102), (5, 146), (6, 12), (7, 57), (8, 53), (9, 46), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 0), (1, 136), (11, 157), (14, 0)]
  | ⟨5, _⟩ => [(0, 0), (1, 131), (5, 142), (7, 141), (11, 64), (15, 0)]
  | ⟨6, _⟩ => [(0, 0), (5, 124), (7, 99), (9, 45), (11, 148), (16, 0)]

/-- BG2 (URLLC) i_LS=2 Z=320 E7 exact minimum-weight codeword. -/
def supp_bg2_ls2_Z320_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 55), (4, 108), (8, 6), (8, 99), (8, 108), (12, 0), (12, 6), (12, 55), (12, 99), (13, 6), (13, 46), (13, 55), (13, 218)]

theorem bg2_ls2_Z320_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 320) tbl_bg2_ls2_E7
    let c := ofSupport 17 320 supp_bg2_ls2_Z320_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls2_E7 (by decide) supp_bg2_ls2_Z320_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 320) supp_bg2_ls2_Z320_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 320) supp_bg2_ls2_Z320_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 3`, first 4 rows. -/
def tbl_bg2_ls3_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 72), (1, 110), (2, 23), (3, 181), (6, 95), (9, 8), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 53), (3, 156), (4, 115), (5, 156), (6, 115), (7, 200), (8, 29), (9, 31), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 152), (1, 131), (3, 46), (4, 191), (8, 91), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 185), (2, 6), (4, 36), (5, 124), (6, 124), (7, 110), (8, 156), (9, 133), (10, 1), (13, 0)]

/-- BG2 (URLLC) i_LS=3 Z=224 E4 exact minimum-weight codeword. -/
def supp_bg2_ls3_Z224_E4_exact : List (Nat × Nat) :=
  [(1, 0), (2, 137), (3, 25), (6, 163), (7, 17), (7, 24), (8, 70), (12, 93)]

theorem bg2_ls3_Z224_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 224) tbl_bg2_ls3_E4
    let c := ofSupport 14 224 supp_bg2_ls3_Z224_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 7 := by
  refine ⟨sparse_check_sound tbl_bg2_ls3_E4 (by decide) supp_bg2_ls3_Z224_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 224) supp_bg2_ls3_Z224_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 224) supp_bg2_ls3_Z224_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=3 Z=224 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls3_Z224_puncE4_exact : List (Nat × Nat) :=
  [(1, 87), (2, 0), (3, 112), (6, 26), (7, 104), (7, 111), (8, 157), (12, 180)]

theorem bg2_ls3_Z224_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 224) tbl_bg2_ls3_E4
    let c := ofSupport 14 224 supp_bg2_ls3_Z224_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 7 := by
  refine ⟨sparse_check_sound tbl_bg2_ls3_E4 (by decide) supp_bg2_ls3_Z224_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 224) supp_bg2_ls3_Z224_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 224) supp_bg2_ls3_Z224_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 3`, first 5 rows. -/
def tbl_bg2_ls3_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 72), (1, 110), (2, 23), (3, 181), (6, 95), (9, 8), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 53), (3, 156), (4, 115), (5, 156), (6, 115), (7, 200), (8, 29), (9, 31), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 152), (1, 131), (3, 46), (4, 191), (8, 91), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 185), (2, 6), (4, 36), (5, 124), (6, 124), (7, 110), (8, 156), (9, 133), (10, 1), (13, 0)]
  | ⟨4, _⟩ => [(0, 200), (1, 16), (11, 101), (14, 0)]

/-- BG2 (URLLC) i_LS=3 Z=224 E5 exact minimum-weight codeword. -/
def supp_bg2_ls3_Z224_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 90), (7, 44), (7, 76), (12, 100), (12, 158), (13, 100), (13, 158)]

theorem bg2_ls3_Z224_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 224) tbl_bg2_ls3_E5
    let c := ofSupport 15 224 supp_bg2_ls3_Z224_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls3_E5 (by decide) supp_bg2_ls3_Z224_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 224) supp_bg2_ls3_Z224_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 224) supp_bg2_ls3_Z224_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 3`, first 6 rows. -/
def tbl_bg2_ls3_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 72), (1, 110), (2, 23), (3, 181), (6, 95), (9, 8), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 53), (3, 156), (4, 115), (5, 156), (6, 115), (7, 200), (8, 29), (9, 31), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 152), (1, 131), (3, 46), (4, 191), (8, 91), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 185), (2, 6), (4, 36), (5, 124), (6, 124), (7, 110), (8, 156), (9, 133), (10, 1), (13, 0)]
  | ⟨4, _⟩ => [(0, 200), (1, 16), (11, 101), (14, 0)]
  | ⟨5, _⟩ => [(0, 185), (1, 138), (5, 170), (7, 219), (11, 193), (15, 0)]

/-- BG2 (URLLC) i_LS=3 Z=224 E6 exact minimum-weight codeword. -/
def supp_bg2_ls3_Z224_E6_exact : List (Nat × Nat) :=
  [(1, 0), (2, 137), (3, 25), (6, 163), (7, 17), (7, 24), (8, 70), (12, 93), (14, 208), (15, 22), (15, 29), (15, 86)]

theorem bg2_ls3_Z224_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 224) tbl_bg2_ls3_E6
    let c := ofSupport 16 224 supp_bg2_ls3_Z224_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 11 := by
  refine ⟨sparse_check_sound tbl_bg2_ls3_E6 (by decide) supp_bg2_ls3_Z224_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 224) supp_bg2_ls3_Z224_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 224) supp_bg2_ls3_Z224_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 3`, first 7 rows. -/
def tbl_bg2_ls3_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 72), (1, 110), (2, 23), (3, 181), (6, 95), (9, 8), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 53), (3, 156), (4, 115), (5, 156), (6, 115), (7, 200), (8, 29), (9, 31), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 152), (1, 131), (3, 46), (4, 191), (8, 91), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 185), (2, 6), (4, 36), (5, 124), (6, 124), (7, 110), (8, 156), (9, 133), (10, 1), (13, 0)]
  | ⟨4, _⟩ => [(0, 200), (1, 16), (11, 101), (14, 0)]
  | ⟨5, _⟩ => [(0, 185), (1, 138), (5, 170), (7, 219), (11, 193), (15, 0)]
  | ⟨6, _⟩ => [(0, 123), (5, 55), (7, 31), (9, 222), (11, 209), (16, 0)]

/-- BG2 (URLLC) i_LS=3 Z=224 E7 exact minimum-weight codeword. -/
def supp_bg2_ls3_Z224_E7_exact : List (Nat × Nat) :=
  [(1, 0), (2, 137), (3, 25), (6, 163), (7, 17), (7, 24), (8, 70), (12, 93), (14, 208), (15, 22), (15, 29), (15, 86), (16, 210), (16, 217)]

theorem bg2_ls3_Z224_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 224) tbl_bg2_ls3_E7
    let c := ofSupport 17 224 supp_bg2_ls3_Z224_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 13 := by
  refine ⟨sparse_check_sound tbl_bg2_ls3_E7 (by decide) supp_bg2_ls3_Z224_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 224) supp_bg2_ls3_Z224_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 224) supp_bg2_ls3_Z224_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 4`, first 4 rows. -/
def tbl_bg2_ls4_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 3), (1, 26), (2, 53), (3, 35), (6, 115), (9, 127), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 19), (3, 94), (4, 104), (5, 66), (6, 84), (7, 98), (8, 69), (9, 50), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 95), (1, 106), (3, 92), (4, 110), (8, 111), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 120), (2, 121), (4, 22), (5, 4), (6, 73), (7, 49), (8, 128), (9, 79), (10, 0), (13, 0)]

/-- BG2 (URLLC) i_LS=4 Z=288 E4 exact minimum-weight codeword. -/
def supp_bg2_ls4_Z288_E4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 49), (7, 32), (7, 94), (12, 271), (12, 284), (13, 271), (13, 284)]

theorem bg2_ls4_Z288_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 288) tbl_bg2_ls4_E4
    let c := ofSupport 14 288 supp_bg2_ls4_Z288_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls4_E4 (by decide) supp_bg2_ls4_Z288_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 288) supp_bg2_ls4_Z288_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 288) supp_bg2_ls4_Z288_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=4 Z=288 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls4_Z288_puncE4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 239), (7, 45), (7, 271), (12, 222), (12, 235), (13, 222), (13, 235)]

theorem bg2_ls4_Z288_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 288) tbl_bg2_ls4_E4
    let c := ofSupport 14 288 supp_bg2_ls4_Z288_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls4_E4 (by decide) supp_bg2_ls4_Z288_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 288) supp_bg2_ls4_Z288_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 288) supp_bg2_ls4_Z288_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 4`, first 5 rows. -/
def tbl_bg2_ls4_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 3), (1, 26), (2, 53), (3, 35), (6, 115), (9, 127), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 19), (3, 94), (4, 104), (5, 66), (6, 84), (7, 98), (8, 69), (9, 50), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 95), (1, 106), (3, 92), (4, 110), (8, 111), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 120), (2, 121), (4, 22), (5, 4), (6, 73), (7, 49), (8, 128), (9, 79), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 42), (1, 24), (11, 51), (14, 0)]

/-- BG2 (URLLC) i_LS=4 Z=288 E5 exact minimum-weight codeword. -/
def supp_bg2_ls4_Z288_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 49), (7, 32), (7, 94), (12, 271), (12, 284), (13, 271), (13, 284)]

theorem bg2_ls4_Z288_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 288) tbl_bg2_ls4_E5
    let c := ofSupport 15 288 supp_bg2_ls4_Z288_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls4_E5 (by decide) supp_bg2_ls4_Z288_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 288) supp_bg2_ls4_Z288_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 288) supp_bg2_ls4_Z288_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 4`, first 6 rows. -/
def tbl_bg2_ls4_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 3), (1, 26), (2, 53), (3, 35), (6, 115), (9, 127), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 19), (3, 94), (4, 104), (5, 66), (6, 84), (7, 98), (8, 69), (9, 50), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 95), (1, 106), (3, 92), (4, 110), (8, 111), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 120), (2, 121), (4, 22), (5, 4), (6, 73), (7, 49), (8, 128), (9, 79), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 42), (1, 24), (11, 51), (14, 0)]
  | ⟨5, _⟩ => [(0, 40), (1, 140), (5, 84), (7, 137), (11, 71), (15, 0)]

/-- BG2 (URLLC) i_LS=4 Z=288 E6 exact minimum-weight codeword. -/
def supp_bg2_ls4_Z288_E6_exact : List (Nat × Nat) :=
  [(5, 0), (5, 49), (7, 32), (7, 94), (12, 271), (12, 284), (13, 271), (13, 284), (15, 183), (15, 204), (15, 245), (15, 253)]

theorem bg2_ls4_Z288_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 288) tbl_bg2_ls4_E6
    let c := ofSupport 16 288 supp_bg2_ls4_Z288_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls4_E6 (by decide) supp_bg2_ls4_Z288_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 288) supp_bg2_ls4_Z288_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 288) supp_bg2_ls4_Z288_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 4`, first 7 rows. -/
def tbl_bg2_ls4_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 3), (1, 26), (2, 53), (3, 35), (6, 115), (9, 127), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 19), (3, 94), (4, 104), (5, 66), (6, 84), (7, 98), (8, 69), (9, 50), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 95), (1, 106), (3, 92), (4, 110), (8, 111), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 120), (2, 121), (4, 22), (5, 4), (6, 73), (7, 49), (8, 128), (9, 79), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 42), (1, 24), (11, 51), (14, 0)]
  | ⟨5, _⟩ => [(0, 40), (1, 140), (5, 84), (7, 137), (11, 71), (15, 0)]
  | ⟨6, _⟩ => [(0, 109), (5, 87), (7, 107), (9, 133), (11, 139), (16, 0)]

/-- BG2 (URLLC) i_LS=4 Z=288 E7 exact minimum-weight codeword. -/
def supp_bg2_ls4_Z288_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 42), (4, 271), (8, 1), (8, 7), (8, 89), (12, 20), (12, 167), (12, 184), (12, 220), (13, 20), (13, 161), (13, 167), (13, 266)]

theorem bg2_ls4_Z288_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 288) tbl_bg2_ls4_E7
    let c := ofSupport 17 288 supp_bg2_ls4_Z288_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls4_E7 (by decide) supp_bg2_ls4_Z288_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 288) supp_bg2_ls4_Z288_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 288) supp_bg2_ls4_Z288_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 5`, first 4 rows. -/
def tbl_bg2_ls5_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 156), (1, 143), (2, 14), (3, 3), (6, 40), (9, 123), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 17), (3, 65), (4, 63), (5, 1), (6, 55), (7, 37), (8, 171), (9, 133), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 98), (1, 168), (3, 107), (4, 82), (8, 142), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 53), (2, 174), (4, 174), (5, 127), (6, 17), (7, 89), (8, 17), (9, 105), (10, 0), (13, 0)]

/-- BG2 (URLLC) i_LS=5 Z=352 E4 exact minimum-weight codeword. -/
def supp_bg2_ls5_Z352_E4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 300), (7, 36), (7, 262), (12, 225), (12, 299), (13, 225), (13, 299)]

theorem bg2_ls5_Z352_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 352) tbl_bg2_ls5_E4
    let c := ofSupport 14 352 supp_bg2_ls5_Z352_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls5_E4 (by decide) supp_bg2_ls5_Z352_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 352) supp_bg2_ls5_Z352_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 352) supp_bg2_ls5_Z352_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=5 Z=352 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls5_Z352_puncE4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 52), (7, 88), (7, 314), (12, 277), (12, 351), (13, 277), (13, 351)]

theorem bg2_ls5_Z352_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 352) tbl_bg2_ls5_E4
    let c := ofSupport 14 352 supp_bg2_ls5_Z352_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls5_E4 (by decide) supp_bg2_ls5_Z352_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 352) supp_bg2_ls5_Z352_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 352) supp_bg2_ls5_Z352_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 5`, first 5 rows. -/
def tbl_bg2_ls5_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 156), (1, 143), (2, 14), (3, 3), (6, 40), (9, 123), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 17), (3, 65), (4, 63), (5, 1), (6, 55), (7, 37), (8, 171), (9, 133), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 98), (1, 168), (3, 107), (4, 82), (8, 142), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 53), (2, 174), (4, 174), (5, 127), (6, 17), (7, 89), (8, 17), (9, 105), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 86), (1, 67), (11, 83), (14, 0)]

/-- BG2 (URLLC) i_LS=5 Z=352 E5 exact minimum-weight codeword. -/
def supp_bg2_ls5_Z352_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 300), (7, 36), (7, 262), (12, 225), (12, 299), (13, 225), (13, 299)]

theorem bg2_ls5_Z352_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 352) tbl_bg2_ls5_E5
    let c := ofSupport 15 352 supp_bg2_ls5_Z352_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls5_E5 (by decide) supp_bg2_ls5_Z352_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 352) supp_bg2_ls5_Z352_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 352) supp_bg2_ls5_Z352_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 5`, first 6 rows. -/
def tbl_bg2_ls5_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 156), (1, 143), (2, 14), (3, 3), (6, 40), (9, 123), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 17), (3, 65), (4, 63), (5, 1), (6, 55), (7, 37), (8, 171), (9, 133), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 98), (1, 168), (3, 107), (4, 82), (8, 142), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 53), (2, 174), (4, 174), (5, 127), (6, 17), (7, 89), (8, 17), (9, 105), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 86), (1, 67), (11, 83), (14, 0)]
  | ⟨5, _⟩ => [(0, 79), (1, 84), (5, 35), (7, 103), (11, 60), (15, 0)]

/-- BG2 (URLLC) i_LS=5 Z=352 E6 exact minimum-weight codeword. -/
def supp_bg2_ls5_Z352_E6_exact : List (Nat × Nat) :=
  [(5, 0), (5, 300), (7, 36), (7, 262), (12, 225), (12, 299), (13, 225), (13, 299), (15, 159), (15, 265), (15, 285), (15, 317)]

theorem bg2_ls5_Z352_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 352) tbl_bg2_ls5_E6
    let c := ofSupport 16 352 supp_bg2_ls5_Z352_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls5_E6 (by decide) supp_bg2_ls5_Z352_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 352) supp_bg2_ls5_Z352_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 352) supp_bg2_ls5_Z352_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 5`, first 7 rows. -/
def tbl_bg2_ls5_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 156), (1, 143), (2, 14), (3, 3), (6, 40), (9, 123), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 17), (3, 65), (4, 63), (5, 1), (6, 55), (7, 37), (8, 171), (9, 133), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 98), (1, 168), (3, 107), (4, 82), (8, 142), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 53), (2, 174), (4, 174), (5, 127), (6, 17), (7, 89), (8, 17), (9, 105), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 86), (1, 67), (11, 83), (14, 0)]
  | ⟨5, _⟩ => [(0, 79), (1, 84), (5, 35), (7, 103), (11, 60), (15, 0)]
  | ⟨6, _⟩ => [(0, 47), (5, 154), (7, 10), (9, 155), (11, 29), (16, 0)]

/-- BG2 (URLLC) i_LS=5 Z=352 E7 exact minimum-weight codeword. -/
def supp_bg2_ls5_Z352_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 125), (4, 323), (8, 60), (8, 79), (8, 320), (12, 62), (12, 149), (12, 241), (12, 289), (13, 43), (13, 62), (13, 149), (13, 178)]

theorem bg2_ls5_Z352_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 352) tbl_bg2_ls5_E7
    let c := ofSupport 17 352 supp_bg2_ls5_Z352_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls5_E7 (by decide) supp_bg2_ls5_Z352_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 352) supp_bg2_ls5_Z352_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 352) supp_bg2_ls5_Z352_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 6`, first 4 rows. -/
def tbl_bg2_ls6_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 143), (1, 19), (2, 176), (3, 165), (6, 196), (9, 13), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 18), (3, 27), (4, 3), (5, 102), (6, 185), (7, 17), (8, 14), (9, 180), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 126), (1, 163), (3, 47), (4, 183), (8, 132), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 36), (2, 48), (4, 18), (5, 111), (6, 203), (7, 3), (8, 191), (9, 160), (10, 0), (13, 0)]

/-- BG2 (URLLC) i_LS=6 Z=208 E4 exact minimum-weight codeword. -/
def supp_bg2_ls6_Z208_E4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 14), (7, 114), (7, 123), (12, 97), (12, 120), (13, 97), (13, 120)]

theorem bg2_ls6_Z208_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 208) tbl_bg2_ls6_E4
    let c := ofSupport 14 208 supp_bg2_ls6_Z208_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls6_E4 (by decide) supp_bg2_ls6_Z208_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 208) supp_bg2_ls6_Z208_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 208) supp_bg2_ls6_Z208_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=6 Z=208 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls6_Z208_puncE4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 194), (7, 100), (7, 109), (12, 83), (12, 106), (13, 83), (13, 106)]

theorem bg2_ls6_Z208_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 208) tbl_bg2_ls6_E4
    let c := ofSupport 14 208 supp_bg2_ls6_Z208_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls6_E4 (by decide) supp_bg2_ls6_Z208_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 208) supp_bg2_ls6_Z208_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 208) supp_bg2_ls6_Z208_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 6`, first 5 rows. -/
def tbl_bg2_ls6_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 143), (1, 19), (2, 176), (3, 165), (6, 196), (9, 13), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 18), (3, 27), (4, 3), (5, 102), (6, 185), (7, 17), (8, 14), (9, 180), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 126), (1, 163), (3, 47), (4, 183), (8, 132), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 36), (2, 48), (4, 18), (5, 111), (6, 203), (7, 3), (8, 191), (9, 160), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 43), (1, 27), (11, 117), (14, 0)]

/-- BG2 (URLLC) i_LS=6 Z=208 E5 exact minimum-weight codeword. -/
def supp_bg2_ls6_Z208_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 14), (7, 114), (7, 123), (12, 97), (12, 120), (13, 97), (13, 120)]

theorem bg2_ls6_Z208_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 208) tbl_bg2_ls6_E5
    let c := ofSupport 15 208 supp_bg2_ls6_Z208_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls6_E5 (by decide) supp_bg2_ls6_Z208_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 208) supp_bg2_ls6_Z208_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 208) supp_bg2_ls6_Z208_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 6`, first 6 rows. -/
def tbl_bg2_ls6_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 143), (1, 19), (2, 176), (3, 165), (6, 196), (9, 13), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 18), (3, 27), (4, 3), (5, 102), (6, 185), (7, 17), (8, 14), (9, 180), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 126), (1, 163), (3, 47), (4, 183), (8, 132), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 36), (2, 48), (4, 18), (5, 111), (6, 203), (7, 3), (8, 191), (9, 160), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 43), (1, 27), (11, 117), (14, 0)]
  | ⟨5, _⟩ => [(0, 136), (1, 49), (5, 36), (7, 132), (11, 62), (15, 0)]

/-- BG2 (URLLC) i_LS=6 Z=208 E6 exact minimum-weight codeword. -/
def supp_bg2_ls6_Z208_E6_exact : List (Nat × Nat) :=
  [(5, 0), (5, 14), (7, 114), (7, 123), (12, 97), (12, 120), (13, 97), (13, 120), (15, 172), (15, 186), (15, 190), (15, 199)]

theorem bg2_ls6_Z208_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 208) tbl_bg2_ls6_E6
    let c := ofSupport 16 208 supp_bg2_ls6_Z208_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls6_E6 (by decide) supp_bg2_ls6_Z208_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 208) supp_bg2_ls6_Z208_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 208) supp_bg2_ls6_Z208_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 6`, first 7 rows. -/
def tbl_bg2_ls6_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 143), (1, 19), (2, 176), (3, 165), (6, 196), (9, 13), (10, 0), (11, 0)]
  | ⟨1, _⟩ => [(0, 18), (3, 27), (4, 3), (5, 102), (6, 185), (7, 17), (8, 14), (9, 180), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 126), (1, 163), (3, 47), (4, 183), (8, 132), (10, 1), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 36), (2, 48), (4, 18), (5, 111), (6, 203), (7, 3), (8, 191), (9, 160), (10, 0), (13, 0)]
  | ⟨4, _⟩ => [(0, 43), (1, 27), (11, 117), (14, 0)]
  | ⟨5, _⟩ => [(0, 136), (1, 49), (5, 36), (7, 132), (11, 62), (15, 0)]
  | ⟨6, _⟩ => [(0, 7), (5, 34), (7, 198), (9, 168), (11, 12), (16, 0)]

/-- BG2 (URLLC) i_LS=6 Z=208 E7 exact minimum-weight codeword. -/
def supp_bg2_ls6_Z208_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 118), (4, 149), (8, 114), (8, 129), (8, 157), (12, 100), (12, 143), (12, 146), (12, 205), (13, 100), (13, 146), (13, 174), (13, 190)]

theorem bg2_ls6_Z208_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 208) tbl_bg2_ls6_E7
    let c := ofSupport 17 208 supp_bg2_ls6_Z208_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls6_E7 (by decide) supp_bg2_ls6_Z208_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 208) supp_bg2_ls6_Z208_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 208) supp_bg2_ls6_Z208_E7_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 7`, first 4 rows. -/
def tbl_bg2_ls7_E4 : Fin 4 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 145), (1, 131), (2, 71), (3, 21), (6, 23), (9, 112), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 142), (3, 174), (4, 183), (5, 27), (6, 96), (7, 23), (8, 9), (9, 167), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 74), (1, 31), (3, 3), (4, 53), (8, 155), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 239), (2, 171), (4, 95), (5, 110), (6, 159), (7, 199), (8, 43), (9, 75), (10, 1), (13, 0)]

/-- BG2 (URLLC) i_LS=7 Z=240 E4 exact minimum-weight codeword. -/
def supp_bg2_ls7_Z240_E4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 64), (7, 153), (7, 236), (12, 37), (12, 130), (13, 37), (13, 130)]

theorem bg2_ls7_Z240_E4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 240) tbl_bg2_ls7_E4
    let c := ofSupport 14 240 supp_bg2_ls7_Z240_E4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls7_E4 (by decide) supp_bg2_ls7_Z240_E4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 240) supp_bg2_ls7_Z240_E4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 240) supp_bg2_ls7_Z240_E4_exact (by decide)).trans rfl

/-- BG2 (URLLC) i_LS=7 Z=240 puncE4 exact minimum-weight codeword. -/
def supp_bg2_ls7_Z240_puncE4_exact : List (Nat × Nat) :=
  [(5, 0), (5, 64), (7, 153), (7, 236), (12, 37), (12, 130), (13, 37), (13, 130)]

theorem bg2_ls7_Z240_puncE4_exact :
    let H := qcFromTable (m := 4) (n := 14) (Z := 240) tbl_bg2_ls7_E4
    let c := ofSupport 14 240 supp_bg2_ls7_Z240_puncE4_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls7_E4 (by decide) supp_bg2_ls7_Z240_puncE4_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 14) (Z := 240) supp_bg2_ls7_Z240_puncE4_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 14) (Z := 240) supp_bg2_ls7_Z240_puncE4_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 7`, first 5 rows. -/
def tbl_bg2_ls7_E5 : Fin 5 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 145), (1, 131), (2, 71), (3, 21), (6, 23), (9, 112), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 142), (3, 174), (4, 183), (5, 27), (6, 96), (7, 23), (8, 9), (9, 167), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 74), (1, 31), (3, 3), (4, 53), (8, 155), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 239), (2, 171), (4, 95), (5, 110), (6, 159), (7, 199), (8, 43), (9, 75), (10, 1), (13, 0)]
  | ⟨4, _⟩ => [(0, 29), (1, 140), (11, 180), (14, 0)]

/-- BG2 (URLLC) i_LS=7 Z=240 E5 exact minimum-weight codeword. -/
def supp_bg2_ls7_Z240_E5_exact : List (Nat × Nat) :=
  [(5, 0), (5, 64), (7, 153), (7, 236), (12, 37), (12, 130), (13, 37), (13, 130)]

theorem bg2_ls7_Z240_E5_exact :
    let H := qcFromTable (m := 5) (n := 15) (Z := 240) tbl_bg2_ls7_E5
    let c := ofSupport 15 240 supp_bg2_ls7_Z240_E5_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 8 ∧ puncWeight c = 8 := by
  refine ⟨sparse_check_sound tbl_bg2_ls7_E5 (by decide) supp_bg2_ls7_Z240_E5_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 15) (Z := 240) supp_bg2_ls7_Z240_E5_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 15) (Z := 240) supp_bg2_ls7_Z240_E5_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 7`, first 6 rows. -/
def tbl_bg2_ls7_E6 : Fin 6 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 145), (1, 131), (2, 71), (3, 21), (6, 23), (9, 112), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 142), (3, 174), (4, 183), (5, 27), (6, 96), (7, 23), (8, 9), (9, 167), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 74), (1, 31), (3, 3), (4, 53), (8, 155), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 239), (2, 171), (4, 95), (5, 110), (6, 159), (7, 199), (8, 43), (9, 75), (10, 1), (13, 0)]
  | ⟨4, _⟩ => [(0, 29), (1, 140), (11, 180), (14, 0)]
  | ⟨5, _⟩ => [(0, 121), (1, 41), (5, 169), (7, 88), (11, 207), (15, 0)]

/-- BG2 (URLLC) i_LS=7 Z=240 E6 exact minimum-weight codeword. -/
def supp_bg2_ls7_Z240_E6_exact : List (Nat × Nat) :=
  [(5, 0), (5, 64), (7, 153), (7, 236), (12, 37), (12, 130), (13, 37), (13, 130), (15, 65), (15, 71), (15, 135), (15, 148)]

theorem bg2_ls7_Z240_E6_exact :
    let H := qcFromTable (m := 6) (n := 16) (Z := 240) tbl_bg2_ls7_E6
    let c := ofSupport 16 240 supp_bg2_ls7_Z240_E6_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 12 ∧ puncWeight c = 12 := by
  refine ⟨sparse_check_sound tbl_bg2_ls7_E6 (by decide) supp_bg2_ls7_Z240_E6_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 16) (Z := 240) supp_bg2_ls7_Z240_E6_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 16) (Z := 240) supp_bg2_ls7_Z240_E6_exact (by decide)).trans rfl

/-- Official ETSI TS 138 212 V17.3.0 BG2, lifting set `i_LS = 7`, first 7 rows. -/
def tbl_bg2_ls7_E7 : Fin 7 → List (Nat × Nat)
  | ⟨0, _⟩ => [(0, 145), (1, 131), (2, 71), (3, 21), (6, 23), (9, 112), (10, 1), (11, 0)]
  | ⟨1, _⟩ => [(0, 142), (3, 174), (4, 183), (5, 27), (6, 96), (7, 23), (8, 9), (9, 167), (11, 0), (12, 0)]
  | ⟨2, _⟩ => [(0, 74), (1, 31), (3, 3), (4, 53), (8, 155), (10, 0), (12, 0), (13, 0)]
  | ⟨3, _⟩ => [(1, 239), (2, 171), (4, 95), (5, 110), (6, 159), (7, 199), (8, 43), (9, 75), (10, 1), (13, 0)]
  | ⟨4, _⟩ => [(0, 29), (1, 140), (11, 180), (14, 0)]
  | ⟨5, _⟩ => [(0, 121), (1, 41), (5, 169), (7, 88), (11, 207), (15, 0)]
  | ⟨6, _⟩ => [(0, 137), (5, 72), (7, 172), (9, 124), (11, 56), (16, 0)]

/-- BG2 (URLLC) i_LS=7 Z=240 E7 exact minimum-weight codeword. -/
def supp_bg2_ls7_Z240_E7_exact : List (Nat × Nat) :=
  [(4, 0), (4, 112), (4, 146), (8, 60), (8, 102), (8, 212), (12, 51), (12, 57), (12, 93), (12, 169), (13, 51), (13, 59), (13, 145), (13, 169)]

theorem bg2_ls7_Z240_E7_exact :
    let H := qcFromTable (m := 7) (n := 17) (Z := 240) tbl_bg2_ls7_E7
    let c := ofSupport 17 240 supp_bg2_ls7_Z240_E7_exact
    IsCodeword H (by decide) c ∧ hammingWeight c = 14 ∧ puncWeight c = 14 := by
  refine ⟨sparse_check_sound tbl_bg2_ls7_E7 (by decide) supp_bg2_ls7_Z240_E7_exact (by decide) (by decide),
          ?_, ?_⟩
  · exact (hammingWeight_ofSupport (n := 17) (Z := 240) supp_bg2_ls7_Z240_E7_exact (by decide)).trans rfl
  · exact (puncWeight_ofSupport (n := 17) (Z := 240) supp_bg2_ls7_Z240_E7_exact (by decide)).trans rfl

end LDPC5G.Witnesses
end
