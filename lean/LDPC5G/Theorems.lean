/-
Copyright (c) 2026 Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark.
Released under MIT license as described in the file LICENSE.
-/
module

public import LDPC5G.Core
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace LDPC5G

lemma mul_add_lt {u q t' Z' : Nat} (hu : u < q) (ht : t' < Z') :
    u * Z' + t' < q * Z' := by
  have h1 : u + 1 ≤ q := hu
  have h2 : (u + 1) * Z' ≤ q * Z' := Nat.mul_le_mul_right Z' h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Cyclic rotation bijection `p ↦ (p + k) mod Z` on `Fin Z`. -/
def rotEquiv {Z : Nat} (hZ : 0 < Z) (k : Nat) : Fin Z ≃ Fin Z where
  toFun p := ⟨(p.val + k) % Z, Nat.mod_lt _ hZ⟩
  invFun p := ⟨(p.val + (Z - k % Z)) % Z, Nat.mod_lt _ hZ⟩
  left_inv p := by
    apply Fin.ext
    dsimp only
    have hk : k % Z < Z := Nat.mod_lt k hZ
    have h1 : ((p.val + k) % Z + (Z - k % Z)) % Z = (p.val + k % Z + (Z - k % Z)) % Z := by
      calc ((p.val + k) % Z + (Z - k % Z)) % Z
          = ((p.val + k) + (Z - k % Z)) % Z := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (p.val + (k + (Z - k % Z))) % Z := by rw [Nat.add_assoc]
        _ = (p.val + (k % Z + (Z - k % Z))) % Z := by
              rw [Nat.add_mod p.val, Nat.add_mod p.val (k % Z + _)]
              have hkmod : (k + (Z - k % Z)) % Z = (k % Z + (Z - k % Z)) % Z := by
                simp [Nat.add_mod]
              rw [hkmod]
        _ = (p.val + k % Z + (Z - k % Z)) % Z := by rw [Nat.add_assoc]
    rw [h1]
    have h2 : p.val + k % Z + (Z - k % Z) = p.val + Z := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  right_inv p := by
    apply Fin.ext
    dsimp only
    have hk : k % Z < Z := Nat.mod_lt k hZ
    have h1 : ((p.val + (Z - k % Z)) % Z + k) % Z = (p.val + (Z - k % Z) + k % Z) % Z := by
      calc ((p.val + (Z - k % Z)) % Z + k) % Z
          = ((p.val + (Z - k % Z)) + k) % Z := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = ((p.val + (Z - k % Z)) + k % Z) % Z := by
              rw [Nat.add_mod (p.val + (Z - k % Z)) k, Nat.add_mod (p.val + (Z - k % Z)) (k % Z), Nat.mod_mod]
    rw [h1]
    have h2 : p.val + (Z - k % Z) + k % Z = p.val + Z := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]

lemma sum_rot_block {Z : Nat} (hZ : 0 < Z) (k : Nat) (f : Fin Z → Nat) :
    (∑ p : Fin Z, f ⟨(p.val + k) % Z, Nat.mod_lt _ hZ⟩) = ∑ p : Fin Z, f p := by
  exact Equiv.sum_comp (rotEquiv hZ k) f

/-- **Theorem 1a (Cyclic Shift Invariance of Codewords):**
Simultaneous cyclic shifting by `k` preserves the parity-check equations `H c = 0`. -/
theorem cyclic_shift_codeword {m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z)
    (k : Nat) (c : Codeword n Z) :
    IsCodeword H hZ c ↔ IsCodeword H hZ (shiftCodeword hZ k c) := by
  have hcheck : ∀ (r : Fin m) (t : Fin Z),
      checkRow H hZ (shiftCodeword hZ k c) r t =
      checkRow H hZ c r ⟨(t.val + k) % Z, Nat.mod_lt _ hZ⟩ := by
    intro r t
    unfold checkRow shiftCodeword
    apply Finset.sum_congr rfl
    intro j _
    cases H.shift r j with
    | none => rfl
    | some s =>
      apply congrArg (c j)
      apply Fin.ext
      dsimp only
      have h1 : ((t.val + s) % Z + k) % Z = (t.val + s + k) % Z := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((t.val + k) % Z + s) % Z = (t.val + k + s) % Z := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2]
      have : t.val + s + k = t.val + k + s := by omega
      rw [this]
  constructor
  · intro hc r t
    rw [hcheck]
    exact hc r ⟨(t.val + k) % Z, Nat.mod_lt _ hZ⟩
  · intro hsc r t
    have h := hsc r ((rotEquiv hZ k).symm t)
    rw [hcheck] at h
    have heq : (⟨(((rotEquiv hZ k).symm t).val + k) % Z, Nat.mod_lt _ hZ⟩ : Fin Z) = t :=
      (rotEquiv hZ k).apply_symm_apply t
    rw [heq] at h
    exact h

/-- **Theorem 1b (Cyclic Shift Invariance of Full Hamming Weight).** -/
theorem cyclic_shift_hammingWeight {n Z : Nat} (hZ : 0 < Z) (k : Nat) (c : Codeword n Z) :
    hammingWeight (shiftCodeword hZ k c) = hammingWeight c := by
  unfold hammingWeight shiftCodeword
  apply Finset.sum_congr rfl
  intro j _
  exact sum_rot_block hZ k (fun p => bitWeight (c j p))

/-- **Theorem 1c (Cyclic Shift Invariance of Left-Punctured Hamming Weight).** -/
theorem cyclic_shift_puncWeight {n Z : Nat} (hZ : 0 < Z) (k : Nat) (c : Codeword n Z) :
    puncWeight (shiftCodeword hZ k c) = puncWeight c := by
  unfold puncWeight shiftCodeword
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rfl
  · exact sum_rot_block hZ k (fun p => bitWeight (c j p))

lemma exists_nonzero_of_hammingWeight_pos {n Z : Nat} {c : Codeword n Z}
    (hw : 0 < hammingWeight c) : ∃ (j : Fin n) (p : Fin Z), c j p ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : hammingWeight c = 0 := by
    unfold hammingWeight
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro p _
    simp [bitWeight, h j p]
  omega

/-- **Theorem 2 (WLOG Canonical Symmetry-Breaking Representative):**
Every nonzero codeword `c` of `H(B, Z)` has a cyclic shift `c'` with the exact same
full and punctured Hamming weights whose minimum active circulant block `b0`
satisfies `c' b0 0 ≠ 0` and `∀ j < b0, ∀ p, c' j p = 0`. -/
theorem wlog_canonical_representative {m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z)
    (c : Codeword n Z) (hc : IsCodeword H hZ c) (hw : 0 < hammingWeight c) :
    ∃ (b0 : Fin n) (k : Fin Z) (c' : Codeword n Z),
      c' = shiftCodeword hZ k.val c ∧
      IsCodeword H hZ c' ∧
      hammingWeight c' = hammingWeight c ∧
      puncWeight c' = puncWeight c ∧
      c' b0 ⟨0, hZ⟩ ≠ 0 ∧
      (∀ (j : Fin n), j.val < b0.val → ∀ (p : Fin Z), c' j p = 0) := by
  obtain ⟨j1, p1, hjp1⟩ := exists_nonzero_of_hammingWeight_pos hw
  have hex : ∃ b : Nat, b < n ∧ ∃ (hb : b < n) (p : Fin Z), c ⟨b, hb⟩ p ≠ 0 :=
    ⟨j1.val, j1.isLt, j1.isLt, p1, hjp1⟩
  let bmin := Nat.find hex
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨hb_lt, _, p0, hp0⟩
  let b0 : Fin n := ⟨bmin, hb_lt⟩
  let c' := shiftCodeword hZ p0.val c
  refine ⟨b0, p0, c', rfl, (cyclic_shift_codeword H hZ p0.val c).mp hc,
          cyclic_shift_hammingWeight hZ p0.val c,
          cyclic_shift_puncWeight hZ p0.val c, ?_, ?_⟩
  · show c b0 ⟨(0 + p0.val) % Z, Nat.mod_lt _ hZ⟩ ≠ 0
    have hidx : (⟨(0 + p0.val) % Z, Nat.mod_lt _ hZ⟩ : Fin Z) = p0 := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt p0.isLt]
    rw [hidx]
    exact hp0
  · intro j hj p
    by_contra hne
    have hlt : j.val < bmin := hj
    have hnot := Nat.find_min hex hlt
    apply hnot
    exact ⟨j.isLt, j.isLt, ⟨(p.val + p0.val) % Z, Nat.mod_lt _ hZ⟩, hne⟩

/-- Structural predicate stating that `Hext` extends `Hcore` (`m1` rows, `n1` cols)
by `e` additional rows and `e` degree-1 identity parity columns (`n1 .. n1+e-1`),
matching 3GPP TS 38.212 BG1 (`m1 ≥ 4, n1 = 22 + m1`) and BG2 (`m1 ≥ 4, n1 = 10 + m1`). -/
structure IsLayerExtension {m1 n1 e Z : Nat}
    (Hcore : QCMatrix m1 n1 Z) (Hext : QCMatrix (m1 + e) (n1 + e) Z) : Prop where
  top_left : ∀ (r : Fin m1) (j : Fin n1),
    Hext.shift ⟨r.val, by omega⟩ ⟨j.val, by omega⟩ = Hcore.shift r j
  top_right_zero : ∀ (r : Fin m1) (k : Fin e),
    Hext.shift ⟨r.val, by omega⟩ ⟨n1 + k.val, by omega⟩ = none
  bot_right_diag : ∀ (r : Fin e) (k : Fin e),
    Hext.shift ⟨m1 + r.val, by omega⟩ ⟨n1 + k.val, by omega⟩ =
      if r.val = k.val then some 0 else none

/-- Core projection of a codeword in `E[m1 + e]` onto the first `n1` blocks `E[m1]`. -/
def projectCore {n1 e Z : Nat} (c : Codeword (n1 + e) Z) : Codeword n1 Z :=
  fun j p => c ⟨j.val, by omega⟩ p

/-- **Theorem 3 (Layer-Extension Monotonicity):**
If `Hext` is a TS 38.212 identity-diagonal layer extension of `Hcore`, then every
nonzero codeword `c` of `Hext` projects to a nonzero codeword `projectCore c` of `Hcore`
with `hammingWeight (projectCore c) ≤ hammingWeight c` and
`puncWeight (projectCore c) ≤ puncWeight c`. -/
theorem layer_extension_monotonicity {m1 n1 e Z : Nat} (hZ : 0 < Z)
    (Hcore : QCMatrix m1 n1 Z) (Hext : QCMatrix (m1 + e) (n1 + e) Z)
    (hext : IsLayerExtension Hcore Hext)
    (c : Codeword (n1 + e) Z) (hc : IsCodeword Hext hZ c) (hw : 0 < hammingWeight c) :
    IsCodeword Hcore hZ (projectCore c) ∧
    0 < hammingWeight (projectCore c) ∧
    hammingWeight (projectCore c) ≤ hammingWeight c ∧
    puncWeight (projectCore c) ≤ puncWeight c := by
  have hcore_cw : IsCodeword Hcore hZ (projectCore c) := by
    intro r t
    have hrow := hc ⟨r.val, by omega⟩ t
    unfold checkRow at hrow ⊢
    rw [Fin.sum_univ_add] at hrow
    have hright : (∑ i : Fin e, match Hext.shift ⟨r.val, by omega⟩ (Fin.natAdd n1 i) with
        | none => (0 : ZMod 2)
        | some s => c (Fin.natAdd n1 i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hi : Fin.natAdd n1 i = ⟨n1 + i.val, by omega⟩ := rfl
      rw [hi, hext.top_right_zero r i]
    have hleft : (∑ j : Fin n1, match Hcore.shift r j with
        | none => (0 : ZMod 2)
        | some s => projectCore c j ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩) =
        ∑ i : Fin n1, match Hext.shift ⟨r.val, by omega⟩ (Fin.castAdd e i) with
        | none => (0 : ZMod 2)
        | some s => c (Fin.castAdd e i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩ := by
      apply Finset.sum_congr rfl; intro j _
      have hj : Fin.castAdd e j = ⟨j.val, by omega⟩ := rfl
      rw [hj, hext.top_left r j]
      cases Hcore.shift r j <;> rfl
    exact hleft.trans ((add_zero _).symm.trans ((congrArg (_ + ·) hright.symm).trans hrow))
  have hwt_le : hammingWeight (projectCore c) ≤ hammingWeight c := by
    unfold hammingWeight projectCore
    rw [Fin.sum_univ_add]
    exact Nat.le_add_right _ _
  have hpunc_le : puncWeight (projectCore c) ≤ puncWeight c := by
    unfold puncWeight projectCore
    rw [Fin.sum_univ_add]
    exact Nat.le_add_right _ _
  have hcore_pos : 0 < hammingWeight (projectCore c) := by
    by_contra h0
    have hcore_all0 : ∀ (j : Fin n1) (p : Fin Z), c ⟨j.val, by omega⟩ p = 0 := by
      intro j p
      by_contra hne
      have hpos : 0 < hammingWeight (projectCore c) := by
        unfold hammingWeight projectCore
        have h1 : 0 < bitWeight (c ⟨j.val, by omega⟩ p) := by simp [bitWeight, hne]
        have h2 : bitWeight (c ⟨j.val, by omega⟩ p) ≤
            ∑ q : Fin Z, bitWeight (c ⟨j.val, by omega⟩ q) :=
          Finset.single_le_sum (f := fun q : Fin Z => bitWeight (c ⟨j.val, by omega⟩ q))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        have h3 : (∑ q : Fin Z, bitWeight (c ⟨j.val, by omega⟩ q)) ≤
            ∑ i : Fin n1, ∑ q : Fin Z, bitWeight (c ⟨i.val, by omega⟩ q) :=
          Finset.single_le_sum (f := fun i : Fin n1 => ∑ q : Fin Z, bitWeight (c ⟨i.val, by omega⟩ q))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      omega
    have hext_all0 : ∀ (k : Fin e) (t : Fin Z), c ⟨n1 + k.val, by omega⟩ t = 0 := by
      intro k t
      have hrow := hc ⟨m1 + k.val, by omega⟩ t
      unfold checkRow at hrow
      rw [Fin.sum_univ_add] at hrow
      have hleft : (∑ i : Fin n1, match Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.castAdd e i) with
          | none => (0 : ZMod 2)
          | some s => c (Fin.castAdd e i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        cases Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.castAdd e i) with
        | none => rfl
        | some s => exact hcore_all0 i ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩
      have hdiag : (∑ i : Fin e, match Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.natAdd n1 i) with
          | none => (0 : ZMod 2)
          | some s => c (Fin.natAdd n1 i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩) =
          c ⟨n1 + k.val, by omega⟩ t := by
        rw [Finset.sum_eq_single k]
        · have hk : Fin.natAdd n1 k = ⟨n1 + k.val, by omega⟩ := rfl
          rw [hk, hext.bot_right_diag k k]
          simp only [↓reduceIte]
          apply congrArg (c ⟨n1 + k.val, by omega⟩)
          apply Fin.ext; simp [Nat.mod_eq_of_lt t.isLt]
        · intro i _ hik
          have hi : Fin.natAdd n1 i = ⟨n1 + i.val, by omega⟩ := rfl
          rw [hi, hext.bot_right_diag k i]
          have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc c ⟨n1 + k.val, by omega⟩ t
          = ∑ i : Fin e, match Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.natAdd n1 i) with
            | none => (0 : ZMod 2)
            | some s => c (Fin.natAdd n1 i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩ := hdiag.symm
        _ = 0 + ∑ i : Fin e, match Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.natAdd n1 i) with
            | none => (0 : ZMod 2)
            | some s => c (Fin.natAdd n1 i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩ := (zero_add _).symm
        _ = (∑ i : Fin n1, match Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.castAdd e i) with
            | none => (0 : ZMod 2)
            | some s => c (Fin.castAdd e i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩) +
            ∑ i : Fin e, match Hext.shift ⟨m1 + k.val, by omega⟩ (Fin.natAdd n1 i) with
            | none => (0 : ZMod 2)
            | some s => c (Fin.natAdd n1 i) ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩ := congrArg (· + _) hleft.symm
        _ = (0 : ZMod 2) := hrow
    obtain ⟨j, p, hne⟩ := exists_nonzero_of_hammingWeight_pos hw
    by_cases hlt : j.val < n1
    · exact hne (hcore_all0 ⟨j.val, hlt⟩ p)
    · have hk : j.val - n1 < e := by omega
      have hjeq : (⟨n1 + (j.val - n1), by omega⟩ : Fin (n1 + e)) = j := by
        apply Fin.ext; dsimp only; omega
      have hz := hext_all0 ⟨j.val - n1, hk⟩ p
      rw [hjeq] at hz
      exact hne hz
  exact ⟨hcore_cw, hcore_pos, hwt_le, hpunc_le⟩

/-- Puncturing injectivity hypothesis: no nonzero codeword of `Hcore` is supported
entirely inside the punctured circulant blocks `{0, 1}`. -/
def PuncturedInjective {m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z) : Prop :=
  ∀ c : Codeword n Z, IsCodeword H hZ c → 0 < hammingWeight c → 0 < puncWeight c

/-- **Corollary 3b (Punctured Layer-Extension Monotonicity under Puncturing Injectivity):**
If `Hext` is a TS 38.212 identity-diagonal layer extension of `Hcore` AND puncturing is
injective on `Hcore` (verified for all 102 standardized 3GPP BG1/BG2 `(BG, i_LS, Z)` lifts),
then every nonzero codeword `c` of `Hext` projects to a codeword `projectCore c` of `Hcore`
with strictly positive punctured weight `0 < puncWeight (projectCore c) ≤ puncWeight c`. -/
theorem punctured_layer_extension_monotonicity {m1 n1 e Z : Nat} (hZ : 0 < Z)
    (Hcore : QCMatrix m1 n1 Z) (Hext : QCMatrix (m1 + e) (n1 + e) Z)
    (hext : IsLayerExtension Hcore Hext)
    (hinj : PuncturedInjective Hcore hZ)
    (c : Codeword (n1 + e) Z) (hc : IsCodeword Hext hZ c) (hw : 0 < hammingWeight c) :
    IsCodeword Hcore hZ (projectCore c) ∧
    0 < puncWeight (projectCore c) ∧
    puncWeight (projectCore c) ≤ puncWeight c := by
  obtain ⟨hc_proj, hw_proj, _, hpunc_le⟩ :=
    layer_extension_monotonicity hZ Hcore Hext hext c hc hw
  exact ⟨hc_proj, hinj (projectCore c) hc_proj hw_proj, hpunc_le⟩

/-- **Theorem 4 (Left-Punctured Weight Bounds):**
For any codeword `c : Codeword n Z`, dropping the first `2Z` systematic bits
satisfies `puncWeight c ≤ hammingWeight c ≤ puncWeight c + 2 * Z`. -/
theorem punctured_weight_bounds {n Z : Nat} (c : Codeword n Z) :
    puncWeight c ≤ hammingWeight c ∧ hammingWeight c ≤ puncWeight c + 2 * Z := by
  constructor
  · unfold puncWeight hammingWeight
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  · unfold puncWeight hammingWeight
    have hsplit : (∑ j : Fin n, ∑ p : Fin Z, bitWeight (c j p)) =
        (∑ j : Fin n, if j.val < 2 then 0 else ∑ p : Fin Z, bitWeight (c j p)) +
        (∑ j : Fin n, if j.val < 2 then ∑ p : Fin Z, bitWeight (c j p) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [hsplit]
    apply Nat.add_le_add_left
    have hblk : ∀ j : Fin n, (if j.val < 2 then ∑ p : Fin Z, bitWeight (c j p) else 0) ≤
        if j.val < 2 then Z else 0 := by
      intro j
      split_ifs
      · calc ∑ p : Fin Z, bitWeight (c j p)
            ≤ ∑ _p : Fin Z, 1 := Finset.sum_le_sum (fun p _ => by unfold bitWeight; split_ifs <;> omega)
          _ = Z := by simp
      · exact le_rfl
    calc (∑ j : Fin n, if j.val < 2 then ∑ p : Fin Z, bitWeight (c j p) else 0)
        ≤ ∑ j : Fin n, if j.val < 2 then Z else 0 := Finset.sum_le_sum (fun j _ => hblk j)
      _ = (Finset.univ.filter (fun j : Fin n => j.val < 2)).card * Z := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * Z := by
          apply Nat.mul_le_mul_right
          have hsub : (Finset.univ.filter (fun j : Fin n => j.val < 2)).card ≤
              (Finset.range 2).card := by
            have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin n => j.val < 2),
                a.val ∈ Finset.range 2 := by
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              simp [Finset.mem_range, ha]
            exact Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h => Fin.ext h)
          simpa using hsub

/-- Modular folding of a codeword `c` of length `n * (q * Z')` down to `n * Z'`. -/
def foldCodeword {n q Z' : Nat} (_hq : 0 < q) (_hZ' : 0 < Z')
    (c : Codeword n (q * Z')) : Codeword n Z' :=
  fun j t' => ∑ u : Fin q, c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩

/-- **Theorem 5 (Modular Reduction Soundness, `Z' ∣ Z`):**
For any exponent matrix `shift`, folding a codeword `c` of `H(shift, q * Z')` modulo `Z'`
yields a codeword of `H(shift, Z')` with `hammingWeight (foldCodeword c) ≤ hammingWeight c`
and `puncWeight (foldCodeword c) ≤ puncWeight c`. -/
theorem modular_reduction_sound {m n q Z' : Nat} (hq : 0 < q) (hZ' : 0 < Z')
    (shift : Fin m → Fin n → Option Nat)
    (c : Codeword n (q * Z'))
    (hc : IsCodeword ⟨shift⟩ (Nat.mul_pos hq hZ') c) :
    IsCodeword ⟨shift⟩ hZ' (foldCodeword hq hZ' c) ∧
    hammingWeight (foldCodeword hq hZ' c) ≤ hammingWeight c ∧
    puncWeight (foldCodeword hq hZ' c) ≤ puncWeight c := by
  have hZ : 0 < q * Z' := Nat.mul_pos hq hZ'
  have hcw : IsCodeword ⟨shift⟩ hZ' (foldCodeword hq hZ' c) := by
    intro r t'
    have hsum0 : (∑ u : Fin q,
        checkRow (⟨shift⟩ : QCMatrix m n (q * Z')) hZ c r ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      exact hc r _
    rw [← hsum0]
    unfold checkRow foldCodeword
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    cases shift r j with
    | none => simp
    | some s =>
      dsimp only
      let d : Nat := (t'.val + s) / Z'
      let stepEquiv : Fin q ≃ Fin q := rotEquiv hq d
      rw [← Equiv.sum_comp stepEquiv (fun u : Fin q => c j ⟨u.val * Z' + (t'.val + s) % Z', mul_add_lt u.isLt (Nat.mod_lt _ hZ')⟩)]
      apply Finset.sum_congr rfl
      intro u _
      apply congrArg (c j)
      apply Fin.ext
      dsimp only [stepEquiv, rotEquiv]
      have hdiv : t'.val + s = d * Z' + (t'.val + s) % Z' := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod (t'.val + s) Z').symm
      have hrem : (t'.val + s) % Z' < Z' := Nat.mod_lt _ hZ'
      have h1 : u.val * Z' + t'.val + s = (u.val + d) * Z' + (t'.val + s) % Z' := by
        conv_lhs => rw [Nat.add_assoc, hdiv, ← Nat.add_assoc, ← Nat.add_mul]
      rw [h1]
      have hqdiv : u.val + d = q * ((u.val + d) / q) + (u.val + d) % q :=
        (Nat.div_add_mod (u.val + d) q).symm
      have h2 : (u.val + d) * Z' + (t'.val + s) % Z' =
          ((u.val + d) % q * Z' + (t'.val + s) % Z') + (q * Z') * ((u.val + d) / q) := by
        conv_lhs => rw [hqdiv, Nat.add_mul]
        have hmul : q * ((u.val + d) / q) * Z' = (q * Z') * ((u.val + d) / q) := by
          rw [Nat.mul_right_comm]
        rw [hmul]; omega
      rw [h2, Nat.add_mul_mod_self_left]
      have hlt : (u.val + d) % q * Z' + (t'.val + s) % Z' < q * Z' :=
        mul_add_lt (Nat.mod_lt _ hq) hrem
      exact (Nat.mod_eq_of_lt hlt).symm
  have hblk_le : ∀ j : Fin n,
      (∑ t' : Fin Z', bitWeight (foldCodeword hq hZ' c j t')) ≤
      ∑ p : Fin (q * Z'), bitWeight (c j p) := by
    intro j
    have hstep1 : (∑ t' : Fin Z', bitWeight (foldCodeword hq hZ' c j t')) ≤
        ∑ t' : Fin Z', ∑ u : Fin q, bitWeight (c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩) := by
      apply Finset.sum_le_sum
      intro t' _
      unfold foldCodeword
      by_cases h0 : (∑ u : Fin q, c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩) = 0
      · simp [bitWeight, h0]
      · have hex : ∃ u : Fin q, c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h0 (Finset.sum_eq_zero (fun u _ => hall u))
        obtain ⟨u0, hu0⟩ := hex
        have hb : bitWeight (∑ u : Fin q, c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩) = 1 := by
          simp [bitWeight, h0]
        rw [hb]
        have hu1 : 1 = bitWeight (c j ⟨u0.val * Z' + t'.val, mul_add_lt u0.isLt t'.isLt⟩) := by
          simp [bitWeight, hu0]
        rw [hu1]
        exact Finset.single_le_sum (f := fun u : Fin q => bitWeight (c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0)
    calc (∑ t' : Fin Z', bitWeight (foldCodeword hq hZ' c j t'))
        ≤ ∑ t' : Fin Z', ∑ u : Fin q, bitWeight (c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩) := hstep1
      _ = ∑ u : Fin q, ∑ t' : Fin Z', bitWeight (c j ⟨u.val * Z' + t'.val, mul_add_lt u.isLt t'.isLt⟩) := Finset.sum_comm
      _ = ∑ p : Fin (q * Z'), bitWeight (c j p) := by
          let eProd : Fin q × Fin Z' ≃ Fin (q * Z') := {
            toFun := fun x => ⟨x.1.val * Z' + x.2.val, mul_add_lt x.1.isLt x.2.isLt⟩
            invFun := fun p => (⟨p.val / Z', (Nat.div_lt_iff_lt_mul hZ').mpr p.isLt⟩,
                                ⟨p.val % Z', Nat.mod_lt _ hZ'⟩)
            left_inv := fun ⟨u, t'⟩ => by
              apply Prod.ext <;> apply Fin.ext <;> dsimp only
              · rw [Nat.mul_comm, Nat.mul_add_div hZ', Nat.div_eq_of_lt t'.isLt, add_zero]
              · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t'.isLt]
            right_inv := fun p => by
              apply Fin.ext; dsimp only
              rw [Nat.mul_comm, Nat.div_add_mod]
          }
          rw [← Fintype.sum_prod_type']
          exact Equiv.sum_comp eProd (fun p => bitWeight (c j p))
  refine ⟨hcw, ?_, ?_⟩
  · unfold hammingWeight
    exact Finset.sum_le_sum (fun j _ => hblk_le j)
  · unfold puncWeight
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact hblk_le j

/-- **Theorem 6 (Doubling Distance Monotonicity, `Z = 2 * Z'`):**
For any exponent matrix `shift` and any nonzero codeword `c` of `H(shift, 2 * Z')`:
1. (Unpunctured, unconditional) There exists a nonzero codeword `u` of `H(shift, Z')`
   with `hammingWeight u ≤ hammingWeight c` and `puncWeight u ≤ puncWeight c`.
2. (Punctured, whenever puncturing blocks `0, 1` is injective on `C(shift, Z')`, as in
   3GPP TS 38.212 BG1 & BG2) If `puncWeight c > 0`, there exists a codeword `u` of
   `H(shift, Z')` with `0 < puncWeight u ≤ puncWeight c`. -/
theorem doubling_distance_monotonicity {m n Z' : Nat} (hZ' : 0 < Z')
    (shift : Fin m → Fin n → Option Nat)
    (c : Codeword n (2 * Z'))
    (hc : IsCodeword ⟨shift⟩ (Nat.mul_pos (by omega : 0 < 2) hZ') c) :
    (0 < hammingWeight c → ∃ u : Codeword n Z',
      IsCodeword ⟨shift⟩ hZ' u ∧ 0 < hammingWeight u ∧
      hammingWeight u ≤ hammingWeight c ∧ puncWeight u ≤ puncWeight c) ∧
    ((∀ v : Codeword n Z', IsCodeword ⟨shift⟩ hZ' v → puncWeight v = 0 → ∀ j t', v j t' = 0) →
      0 < puncWeight c → ∃ u : Codeword n Z',
      IsCodeword ⟨shift⟩ hZ' u ∧ 0 < puncWeight u ∧
      puncWeight u ≤ puncWeight c) := by
  have h2 : (0 : Nat) < 2 := by omega
  have hZ : 0 < 2 * Z' := Nat.mul_pos h2 hZ'
  have hfold := modular_reduction_sound h2 hZ' shift c hc
  let u0 : Codeword n Z' := fun j t' => c j ⟨t'.val, by omega⟩
  have hhalf_cw : (∀ (j : Fin n) (t' : Fin Z'), foldCodeword h2 hZ' c j t' = 0) →
      IsCodeword ⟨shift⟩ hZ' u0 := by
    intro hper r t'
    have hperiod : ∀ (j : Fin n) (p : Fin (2 * Z')),
        c j p = c j ⟨p.val % Z', by have := Nat.mod_lt p.val hZ'; omega⟩ := by
      intro j p
      have h0 := hper j ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩
      unfold foldCodeword at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_one, one_mul] at h0
      have hchar : ∀ (a b : ZMod 2), a + b = 0 → a = b := by decide
      have heq := hchar _ _ h0
      by_cases hlt : p.val < Z'
      · have hmod : p.val % Z' = p.val := Nat.mod_eq_of_lt hlt
        apply congrArg (c j); apply Fin.ext; exact hmod.symm
      · have hge : Z' ≤ p.val := Nat.le_of_not_lt hlt
        have hlt2 : p.val - Z' < Z' := by omega
        have hmod : p.val % Z' = p.val - Z' := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        have hp_eq : (⟨Z' + p.val % Z', by omega⟩ : Fin (2 * Z')) = p := by
          apply Fin.ext; dsimp only; omega
        rw [hp_eq] at heq
        exact heq.symm
    have hrow := hc r ⟨t'.val, by omega⟩
    rw [← hrow]
    unfold checkRow u0
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    cases shift r j with
    | none => rfl
    | some s =>
      dsimp only
      rw [hperiod j ⟨(t'.val + s) % (2 * Z'), Nat.mod_lt _ hZ⟩]
      apply congrArg (c j); apply Fin.ext; dsimp only
      have hdvd : Z' ∣ 2 * Z' := ⟨2, by omega⟩
      exact (Nat.mod_mod_of_dvd (t'.val + s) hdvd).symm
  have hhalf_blk : ∀ j : Fin n,
      (∑ t' : Fin Z', bitWeight (u0 j t')) ≤ ∑ p : Fin (2 * Z'), bitWeight (c j p) := by
    intro j
    let f : Fin Z' → Fin (2 * Z') := fun t' => ⟨t'.val, by omega⟩
    have hinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    calc ∑ t' : Fin Z', bitWeight (u0 j t')
        = ∑ p ∈ Finset.univ.image f, bitWeight (c j p) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      _ ≤ ∑ p ∈ Finset.univ, bitWeight (c j p) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hhalf_wt : hammingWeight u0 ≤ hammingWeight c :=
    Finset.sum_le_sum (fun j _ => hhalf_blk j)
  have hhalf_punc : puncWeight u0 ≤ puncWeight c := by
    unfold puncWeight
    apply Finset.sum_le_sum; intro j _; split_ifs
    · exact le_rfl
    · exact hhalf_blk j
  have hper_nonzero : ∀ (hper : ∀ (j : Fin n) (t' : Fin Z'), foldCodeword h2 hZ' c j t' = 0)
      (j : Fin n) (p : Fin (2 * Z')), c j p ≠ 0 →
      u0 j ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩ ≠ 0 := by
    intro hper j p hne
    have hchar : ∀ (a b : ZMod 2), a + b = 0 → a = b := by decide
    have h0 := hper j ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩
    unfold foldCodeword at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_one, one_mul] at h0
    have heq := hchar _ _ h0
    unfold u0
    by_cases hlt : p.val < Z'
    · have : (⟨p.val % Z', by have := Nat.mod_lt p.val hZ'; omega⟩ : Fin (2 * Z')) = p := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hlt
      rw [this]; exact hne
    · have hge : Z' ≤ p.val := Nat.le_of_not_lt hlt
      have hlt2 : p.val - Z' < Z' := by omega
      have hmod : p.val % Z' = p.val - Z' := by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have hp_eq : (⟨Z' + p.val % Z', by omega⟩ : Fin (2 * Z')) = p := by
        apply Fin.ext; dsimp only; omega
      rw [heq, hp_eq]; exact hne
  constructor
  · intro hw
    by_cases hf : 0 < hammingWeight (foldCodeword h2 hZ' c)
    · exact ⟨foldCodeword h2 hZ' c, hfold.1, hf, hfold.2.1, hfold.2.2⟩
    · have hper : ∀ (j : Fin n) (t' : Fin Z'), foldCodeword h2 hZ' c j t' = 0 := by
        intro j t'
        by_contra hne
        have hpos : 0 < hammingWeight (foldCodeword h2 hZ' c) := by
          unfold hammingWeight
          have h1 : 0 < bitWeight (foldCodeword h2 hZ' c j t') := by simp [bitWeight, hne]
          have h2' := Finset.single_le_sum (f := fun p : Fin Z' => bitWeight (foldCodeword h2 hZ' c j p))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t')
          have h3' := Finset.single_le_sum (f := fun i : Fin n => ∑ p : Fin Z', bitWeight (foldCodeword h2 hZ' c i p))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        exact hf hpos
      have hu0_pos : 0 < hammingWeight u0 := by
        obtain ⟨j, p, hne⟩ := exists_nonzero_of_hammingWeight_pos hw
        have hu_ne := hper_nonzero hper j p hne
        unfold hammingWeight
        have h1 : 0 < bitWeight (u0 j ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩) := by simp [bitWeight, hu_ne]
        have h2' := Finset.single_le_sum (f := fun q : Fin Z' => bitWeight (u0 j q))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩)
        have h3' := Finset.single_le_sum (f := fun i : Fin n => ∑ q : Fin Z', bitWeight (u0 i q))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      exact ⟨u0, hhalf_cw hper, hu0_pos, hhalf_wt, hhalf_punc⟩
  · intro huniq hp
    by_cases hf : 0 < puncWeight (foldCodeword h2 hZ' c)
    · exact ⟨foldCodeword h2 hZ' c, hfold.1, hf, hfold.2.2⟩
    · have hfp0 : puncWeight (foldCodeword h2 hZ' c) = 0 := by omega
      have hper : ∀ (j : Fin n) (t' : Fin Z'), foldCodeword h2 hZ' c j t' = 0 :=
        huniq (foldCodeword h2 hZ' c) hfold.1 hfp0
      have hex_punc : ∃ (j : Fin n) (p : Fin (2 * Z')), ¬(j.val < 2) ∧ c j p ≠ 0 := by
        by_contra hall
        push Not at hall
        have hp0 : puncWeight c = 0 := by
          unfold puncWeight
          apply Finset.sum_eq_zero
          intro j _
          split_ifs with hlt
          · rfl
          · apply Finset.sum_eq_zero; intro p _; simp [bitWeight, hall j p (by omega)]
        omega
      obtain ⟨j, p, hj2, hne⟩ := hex_punc
      have hu_ne := hper_nonzero hper j p hne
      have hu0_ppos : 0 < puncWeight u0 := by
        unfold puncWeight
        have h1 : 0 < bitWeight (u0 j ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩) := by simp [bitWeight, hu_ne]
        have h2' := Finset.single_le_sum (f := fun q : Fin Z' => bitWeight (u0 j q))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨p.val % Z', Nat.mod_lt p.val hZ'⟩)
        have h3' := Finset.single_le_sum
          (f := fun i : Fin n => if i.val < 2 then 0 else ∑ q : Fin Z', bitWeight (u0 i q))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [hj2, ↓reduceIte] at h3'
        omega
      exact ⟨u0, hhalf_cw hper, hu0_ppos, hhalf_punc⟩

end LDPC5G
end
