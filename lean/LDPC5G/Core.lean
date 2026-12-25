/-
Copyright (c) 2026 Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace LDPC5G

/-- A quasi-cyclic parity-check matrix with `m` block rows, `n` block columns,
and lifting size `Z`. An entry `some s` represents the `Z × Z` identity matrix
circularly right-shifted by `s mod Z`; `none` represents the `Z × Z` zero block. -/
structure QCMatrix (m n Z : Nat) where
  shift : Fin m → Fin n → Option Nat

/-- A binary vector partitioned into `n` circulant blocks of length `Z`. -/
abbrev Codeword (n Z : Nat) := Fin n → Fin Z → ZMod 2

/-- Check equation `(r, t)` of `H(B, Z)` over `ZMod 2`. -/
def checkRow {m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z)
    (c : Codeword n Z) (r : Fin m) (t : Fin Z) : ZMod 2 :=
  ∑ j : Fin n, match H.shift r j with
    | none => 0
    | some s => c j ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩

/-- `c` is a valid codeword of `H` iff every parity check `(r, t)` evaluates to `0` in `ZMod 2`. -/
def IsCodeword {m n Z : Nat} (H : QCMatrix m n Z) (hZ : 0 < Z) (c : Codeword n Z) : Prop :=
  ∀ (r : Fin m) (t : Fin Z), checkRow H hZ c r t = 0

/-- Indicator weight of a `ZMod 2` entry (`0` or `1`). -/
def bitWeight (x : ZMod 2) : Nat :=
  if x = 0 then 0 else 1

/-- Total Hamming weight of `c : Codeword n Z`. -/
def hammingWeight {n Z : Nat} (c : Codeword n Z) : Nat :=
  ∑ j : Fin n, ∑ p : Fin Z, bitWeight (c j p)

/-- Left-punctured Hamming weight of `c : Codeword n Z`, dropping the first `2Z`
systematic bits (circulant blocks `0` and `1`), as specified by 3GPP TS 38.212. -/
def puncWeight {n Z : Nat} (c : Codeword n Z) : Nat :=
  ∑ j : Fin n, if j.val < 2 then 0 else ∑ p : Fin Z, bitWeight (c j p)

/-- Simultaneous cyclic shift of every circulant block by `k` positions. -/
def shiftCodeword {n Z : Nat} (hZ : 0 < Z) (k : Nat) (c : Codeword n Z) : Codeword n Z :=
  fun j p => c j ⟨(p.val + k) % Z, Nat.mod_lt _ hZ⟩

/-- Construct a `Codeword n Z` from an explicit sparse list of active `(block, position)` pairs. -/
def ofSupport (n Z : Nat) (L : List (Nat × Nat)) : Codeword n Z :=
  fun j p => if (j.val, p.val) ∈ L then (1 : ZMod 2) else 0

/-- Count occurrences of a key `x` in a list of `Nat`. -/
def countNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if x = y then 1 else 0) + countNat x ys

/-- Check that every element in `L` appears an even number of times. -/
def allEvenCounts (L : List Nat) : Bool :=
  L.all (fun x => countNat x L % 2 == 0)

/-- Lookup shift entry for `(r, b)` from a sparse list of `(col, shift)` entries for row `r`. -/
def lookupShift (rowEntries : List (Nat × Nat)) (b : Nat) : Option Nat :=
  match rowEntries.find? (fun p => p.1 == b) with
  | some (_, s) => some s
  | none => none

/-- Build a `QCMatrix m n Z` directly from a row-indexed table `table : Fin m → List (Nat × Nat)`. -/
def qcFromTable {m n Z : Nat} (table : Fin m → List (Nat × Nat)) : QCMatrix m n Z where
  shift r j := lookupShift (table r) j.val

/-- Collect the multiset of check indices `(pos + Z - shift % Z) % Z` hit by `L` in `rowEntries`. -/
def hitChecks (rowEntries : List (Nat × Nat)) (Z : Nat) (L : List (Nat × Nat)) : List Nat :=
  L.filterMap fun (b, pos) =>
    match lookupShift rowEntries b with
    | none => none
    | some s => some ((pos + Z - s % Z) % Z)

/-- Computable sparse check that `L` has valid distinct coordinates in `[0, n) × [0, Z)`. -/
def validSupport (n Z : Nat) (L : List (Nat × Nat)) : Bool :=
  L.all (fun p => p.1 < n && p.2 < Z) && L.Nodup

/-- Computable check that `L` satisfies row `rowEntries` modulo `Z`. -/
def checkRowSparse (rowEntries : List (Nat × Nat)) (Z : Nat) (L : List (Nat × Nat)) : Bool :=
  allEvenCounts (hitChecks rowEntries Z L)

/-- Computable check of ALL rows `0 .. m-1` of a table. -/
def checkAllRowsSparse {m : Nat} (table : Fin m → List (Nat × Nat)) (Z : Nat)
    (L : List (Nat × Nat)) : Bool :=
  (List.finRange m).all (fun r => checkRowSparse (table r) Z L)

lemma mod_add_shift_iff {Z t p s : Nat} (hZ : 0 < Z) (ht : t < Z) (hp : p < Z) :
    (t + s) % Z = p ↔ t = (p + Z - s % Z) % Z := by
  have hs : s % Z < Z := Nat.mod_lt s hZ
  constructor
  · intro h
    have h1 : (t + s % Z) % Z = p := by
      rw [← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (p + Z - s % Z) % Z = ((t + s % Z) % Z + Z - s % Z) % Z := by rw [h1]
    rw [h2]
    by_cases hlt : t + s % Z < Z
    · rw [Nat.mod_eq_of_lt hlt]
      have : t + s % Z + Z - s % Z = t + Z := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hge : Z ≤ t + s % Z := Nat.le_of_not_lt hlt
      have hlt2 : t + s % Z - Z < Z := by omega
      have hmod : (t + s % Z) % Z = t + s % Z - Z := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have : t + s % Z - Z + Z - s % Z = t := by omega
      rw [this, Nat.mod_eq_of_lt ht]
  · intro h
    rw [h]
    have h1 : ((p + Z - s % Z) % Z + s) % Z = ((p + Z - s % Z) + s % Z) % Z := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (p + Z - s % Z) (s % Z), Nat.mod_mod]
    rw [h1]
    have : p + Z - s % Z + s % Z = p + Z := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]

lemma zmod2_cast_nat_eq_zero_iff (k : Nat) : ((k : ZMod 2) = 0) ↔ k % 2 = 0 := by
  have h : (k : ZMod 2) = ((k % 2 : Nat) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
  · simp [h1]

lemma countNat_eq_zero_of_not_mem {x : Nat} {L : List Nat} (h : x ∉ L) : countNat x L = 0 := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    have h1 : x ≠ a := fun hx => h (by simp [hx])
    have h2 : x ∉ tl := fun hx => h (by simp [hx])
    simp [countNat, h1, ih h2]

lemma allEvenCounts_spec {L : List Nat} (h : allEvenCounts L = true) (t : Nat) :
    countNat t L % 2 = 0 := by
  by_cases hmem : t ∈ L
  · simp only [allEvenCounts, List.all_eq_true, beq_iff_eq] at h
    exact h t hmem
  · rw [countNat_eq_zero_of_not_mem hmem]

lemma checkRow_ofSupport_eq_count {m n Z : Nat} (table : Fin m → List (Nat × Nat))
    (hZ : 0 < Z) (L : List (Nat × Nat))
    (hvalid : ∀ p ∈ L, p.1 < n ∧ p.2 < Z) (hnd : L.Nodup)
    (r : Fin m) (t : Fin Z) :
    checkRow (qcFromTable (n := n) (Z := Z) table) hZ (ofSupport n Z L) r t =
      ((countNat t.val (hitChecks (table r) Z L) : Nat) : ZMod 2) := by
  induction L with
  | nil =>
    unfold checkRow ofSupport hitChecks countNat
    simp only [List.not_mem_nil, ↓reduceIte, List.filterMap_nil, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro j _
    cases (qcFromTable (n := n) (Z := Z) table).shift r j <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, pos⟩
    rw [List.nodup_cons] at hnd
    have hhd : b < n ∧ pos < Z := hvalid (b, pos) (by simp)
    have htl : ∀ p ∈ tl, p.1 < n ∧ p.2 < Z := fun p hp => hvalid p (by simp [hp])
    have hsplit : ∀ (j : Fin n) (p : Fin Z),
        ofSupport n Z ((b, pos) :: tl) j p =
          (if j.val = b ∧ p.val = pos then (1 : ZMod 2) else 0) + ofSupport n Z tl j p := by
      intro j p
      unfold ofSupport
      by_cases hjp : j.val = b ∧ p.val = pos
      · rcases hjp with ⟨hjb, hpp⟩
        simp [hjb, hpp, hnd.1]
      · have hne : (j.val, p.val) ≠ (b, pos) := by
          intro heq; apply hjp; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        simp [hjp, hne]
    have hcr : checkRow (qcFromTable (n := n) (Z := Z) table) hZ (ofSupport n Z ((b, pos) :: tl)) r t =
        (∑ j : Fin n, match lookupShift (table r) j.val with
          | none => (0 : ZMod 2)
          | some s => if j.val = b ∧ (t.val + s) % Z = pos then (1 : ZMod 2) else 0) +
        checkRow (qcFromTable (n := n) (Z := Z) table) hZ (ofSupport n Z tl) r t := by
      unfold checkRow qcFromTable
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      cases hls : lookupShift (table r) j.val with
      | none => simp
      | some s => exact hsplit j ⟨(t.val + s) % Z, Nat.mod_lt _ hZ⟩
    rw [hcr, ih htl hnd.2]
    have hsingle : (∑ j : Fin n, match lookupShift (table r) j.val with
          | none => (0 : ZMod 2)
          | some s => if j.val = b ∧ (t.val + s) % Z = pos then (1 : ZMod 2) else 0) =
        match lookupShift (table r) b with
        | none => (0 : ZMod 2)
        | some s => if (t.val + s) % Z = pos then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_eq_single ⟨b, hhd.1⟩]
      · simp
      · intro j _ hne
        have hjne : j.val ≠ b := fun h => hne (Fin.ext h)
        cases lookupShift (table r) j.val <;> simp [hjne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    unfold hitChecks
    simp only [List.filterMap_cons]
    cases hlook : lookupShift (table r) b with
    | none => simp
    | some s =>
      simp only [countNat, Nat.cast_add]
      have hiff : (t.val + s) % Z = pos ↔ t.val = (pos + Z - s % Z) % Z :=
        mod_add_shift_iff hZ t.isLt hhd.2
      by_cases hcond : t.val = (pos + Z - s % Z) % Z
      · have hc2 : (t.val + s) % Z = pos := hiff.mpr hcond
        simp only [hc2, ↓reduceIte]
        simp only [hcond, ↓reduceIte, Nat.cast_one]
      · have hc2 : ¬((t.val + s) % Z = pos) := fun hc => hcond (hiff.mp hc)
        simp only [hc2, ↓reduceIte]
        simp only [hcond, ↓reduceIte, Nat.cast_zero]

/-- Soundness theorem: if `validSupport` and `checkAllRowsSparse` both return `true`,
then `ofSupport n Z L` is a genuine `ZMod 2` codeword of `qcFromTable table`. -/
theorem sparse_check_sound {m n Z : Nat} (table : Fin m → List (Nat × Nat))
    (hZ : 0 < Z) (L : List (Nat × Nat))
    (hval : validSupport n Z L = true)
    (hsyn : checkAllRowsSparse table Z L = true) :
    IsCodeword (qcFromTable (n := n) (Z := Z) table) hZ (ofSupport n Z L) := by
  simp only [validSupport, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
  have hbounds : ∀ p ∈ L, p.1 < n ∧ p.2 < Z := fun p hp => hval.1 p hp
  have hnd : L.Nodup := hval.2
  simp only [checkAllRowsSparse, List.all_eq_true] at hsyn
  intro r t
  have hr : checkRowSparse (table r) Z L = true := hsyn r (List.mem_finRange r)
  rw [checkRow_ofSupport_eq_count table hZ L hbounds hnd r t]
  rw [zmod2_cast_nat_eq_zero_iff]
  exact allEvenCounts_spec hr t.val

/-- Exact Hamming weight of `ofSupport n Z L` for any valid distinct support list `L`. -/
theorem hammingWeight_ofSupport {n Z : Nat} (L : List (Nat × Nat))
    (hval : validSupport n Z L = true) :
    hammingWeight (ofSupport n Z L) = L.length := by
  simp only [validSupport, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨hbounds, hnd⟩
  induction L with
  | nil =>
    simp [hammingWeight, ofSupport, bitWeight]
  | cons hd tl ih =>
    rcases hd with ⟨b, pos⟩
    rw [List.nodup_cons] at hnd
    have hhd : b < n ∧ pos < Z := hbounds (b, pos) (by simp)
    have htl : ∀ p ∈ tl, p.1 < n ∧ p.2 < Z := fun p hp => hbounds p (by simp [hp])
    have hsplit : ∀ (j : Fin n) (p : Fin Z),
        bitWeight (ofSupport n Z ((b, pos) :: tl) j p) =
          (if j.val = b ∧ p.val = pos then 1 else 0) + bitWeight (ofSupport n Z tl j p) := by
      intro j p
      unfold ofSupport bitWeight
      by_cases hjp : j.val = b ∧ p.val = pos
      · rcases hjp with ⟨hjb, hpp⟩
        simp [hjb, hpp, hnd.1]
      · have hne : (j.val, p.val) ≠ (b, pos) := by
          intro heq; apply hjp; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        simp [hjp, hne]
    have hsum : hammingWeight (ofSupport n Z ((b, pos) :: tl)) =
        (∑ j : Fin n, ∑ p : Fin Z, if j.val = b ∧ p.val = pos then 1 else 0) +
        hammingWeight (ofSupport n Z tl) := by
      unfold hammingWeight
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hsingle : (∑ j : Fin n, ∑ p : Fin Z, if j.val = b ∧ p.val = pos then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨b, hhd.1⟩]
      · rw [Finset.sum_eq_single ⟨pos, hhd.2⟩]
        · simp
        · intro p _ hp; simp [Fin.ext_iff.not.mp hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro p _
        simp [Fin.ext_iff.not.mp hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsingle, ih htl hnd.2]
    simp [Nat.add_comm]

/-- Exact left-punctured Hamming weight of `ofSupport n Z L` (dropping blocks `0` and `1`). -/
theorem puncWeight_ofSupport {n Z : Nat} (L : List (Nat × Nat))
    (hval : validSupport n Z L = true) :
    puncWeight (ofSupport n Z L) = (L.filter (fun p => 2 ≤ p.1)).length := by
  simp only [validSupport, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨hbounds, hnd⟩
  induction L with
  | nil =>
    simp [puncWeight, ofSupport, bitWeight]
  | cons hd tl ih =>
    rcases hd with ⟨b, pos⟩
    rw [List.nodup_cons] at hnd
    have hhd : b < n ∧ pos < Z := hbounds (b, pos) (by simp)
    have htl : ∀ p ∈ tl, p.1 < n ∧ p.2 < Z := fun p hp => hbounds p (by simp [hp])
    have hsplit : ∀ (j : Fin n) (p : Fin Z),
        bitWeight (ofSupport n Z ((b, pos) :: tl) j p) =
          (if j.val = b ∧ p.val = pos then 1 else 0) + bitWeight (ofSupport n Z tl j p) := by
      intro j p
      unfold ofSupport bitWeight
      by_cases hjp : j.val = b ∧ p.val = pos
      · rcases hjp with ⟨hjb, hpp⟩
        simp [hjb, hpp, hnd.1]
      · have hne : (j.val, p.val) ≠ (b, pos) := by
          intro heq; apply hjp; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        simp [hjp, hne]
    have hsum : puncWeight (ofSupport n Z ((b, pos) :: tl)) =
        (∑ j : Fin n, if j.val < 2 then 0 else ∑ p : Fin Z, if j.val = b ∧ p.val = pos then 1 else 0) +
        puncWeight (ofSupport n Z tl) := by
      unfold puncWeight
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs
      · simp
      · simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsum, ih htl hnd.2]
    have hsingle : (∑ j : Fin n, if j.val < 2 then 0 else ∑ p : Fin Z, if j.val = b ∧ p.val = pos then 1 else 0) =
        if 2 ≤ b then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨b, hhd.1⟩]
      · by_cases hb : 2 ≤ b
        · have hnotlt : ¬(b < 2) := by omega
          simp only [hnotlt, ↓reduceIte, hb]
          rw [Finset.sum_eq_single ⟨pos, hhd.2⟩]
          · simp
          · intro p _ hp; simp [Fin.ext_iff.not.mp hp]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hlt : b < 2 := by omega
          simp [hlt, hb]
      · intro j _ hj
        split_ifs
        · rfl
        · apply Finset.sum_eq_zero; intro p _; simp [Fin.ext_iff.not.mp hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    by_cases hb : 2 ≤ b
    · simp [hb, Nat.add_comm]
    · simp [hb]

end LDPC5G
end
