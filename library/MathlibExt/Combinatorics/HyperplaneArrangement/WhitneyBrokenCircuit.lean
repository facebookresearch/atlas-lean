/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Whitney's broken-circuit theorem for affine hyperplanes over a finite field

Whitney's broken-circuit theorem (H. Whitney, *A Logical Expansion in Mathematics*, 1932),
formalized here in a form for a finite family of affine hyperplanes `a i ⬝ u = b i` of `K ^ d`,
`K` a finite field: the number of points lying on none of them is the alternating sum, over the
subfamilies that contain no broken circuit, of the number of points lying on all of them.

## Main results

* `AffineArrangement.card_solSet`: a consistent affine system `A u = b` over `K` has
  `card K ^ (d - rank A)` solutions.
* `AffineArrangement.card_avoiding_eq_sum`: inclusion-exclusion for the points avoiding every
  hyperplane of the family.
* `AffineArrangement.card_avoiding_eq_nbc_sum`: Whitney's theorem, the alternating sum over the
  subfamilies free of broken circuits.
* `AffineArrangement.card_avoiding_eq_nbc_pow`: its power form, each consistent subfamily `B`
  free of broken circuits contributing `(-1) ^ |B| * card K ^ (d - |B|)`.

A normal `a i` may be zero, so a "hyperplane" may also be empty or the whole space. Circuits are
minimal subfamilies whose augmented equations `(a i, b i)` are linearly dependent, so a circuit
may be inconsistent (three parallel lines), and a broken circuit is a circuit without its least
member, for a fixed linear order of the family. A subfamily containing a broken circuit is paired
with the one obtained by toggling the largest element that is the least member of a circuit whose
other members lie in it; the pairs cancel.
-/

@[expose] public section

namespace AffineArrangement

open Finset Module

section Solutions

variable {K : Type*} [Field K] [Fintype K] {d : ℕ} {m : Type*}

/-- The solution set of the affine system `A u = b` over `K`, as a subtype. -/
abbrev SolSet (A : Matrix m (Fin d) K) (b : m → K) :=
  {u : Fin d → K // A.mulVec u = b}

namespace Internal

omit [Fintype K] in
/-- An inconsistent affine system has no solution. -/
private theorem solSet_isEmpty (A : Matrix m (Fin d) K) (b : m → K)
    (hb : b ∉ Set.range A.mulVecLin) : IsEmpty (SolSet A b) :=
  ⟨fun u => hb ⟨u.1, u.2⟩⟩

end Internal

/-- A consistent system `A u = b` over `K` in `d` unknowns has `card K ^ (d - rank A)` solutions. -/
theorem card_solSet (A : Matrix m (Fin d) K) (b : m → K)
    (hb : b ∈ Set.range A.mulVecLin) : Nat.card (SolSet A b) = Fintype.card K ^ (d - A.rank) := by
  classical
  have : Fintype (LinearMap.ker A.mulVecLin) := Fintype.ofFinite _
  obtain ⟨u₀, hu₀⟩ := hb
  have hker : Nat.card (LinearMap.ker A.mulVecLin) = Fintype.card K ^ (d - A.rank) := by
    have hcard : Nat.card (LinearMap.ker A.mulVecLin)
        = Fintype.card K ^ finrank K (LinearMap.ker A.mulVecLin) := by
      simpa using (Module.card_eq_pow_finrank (K := K)
        (V := (LinearMap.ker A.mulVecLin : Submodule K (Fin d → K))))
    have hrk : finrank K (LinearMap.range A.mulVecLin)
        + finrank K (LinearMap.ker A.mulVecLin) = d := by
      have := LinearMap.finrank_range_add_finrank_ker (f := A.mulVecLin)
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hker_eq : finrank K (LinearMap.ker A.mulVecLin) = d - A.rank := by
      have : A.rank = finrank K (LinearMap.range A.mulVecLin) := rfl
      omega
    rw [hcard, hker_eq]
  have e : SolSet A b ≃ LinearMap.ker A.mulVecLin :=
    { toFun := fun u => ⟨u.1 - u₀, by
        have : A.mulVec (u.1 - u₀) = A.mulVec u.1 - A.mulVec u₀ := by
          simp [Matrix.mulVec_sub]
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, this, u.2]
        rw [show A.mulVec u₀ = b from hu₀]
        simp⟩
      invFun := fun k => ⟨k.1 + u₀, by
        have hk : A.mulVec k.1 = 0 := by
          have hk' : A.mulVecLin k.1 = 0 := LinearMap.mem_ker.mp k.2
          rwa [Matrix.mulVecLin_apply] at hk'
        have : A.mulVec (k.1 + u₀) = A.mulVec k.1 + A.mulVec u₀ := by
          simp [Matrix.mulVec_add]
        rw [this, hk, show A.mulVec u₀ = b from hu₀, zero_add]⟩
      left_inv := fun u => by ext1; simp
      right_inv := fun k => by ext1; simp }
  rw [Nat.card_congr e, hker]

end Solutions

section InclusionExclusion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} {ι : Type*}

/-- The points of `K ^ d` lying on none of the affine hyperplanes `a i ⬝ u = b i`. -/
def avoiding [Fintype ι] (a : ι → (Fin d → K)) (b : ι → K) : Finset (Fin d → K) :=
  {u | ∀ i, (Matrix.of a).mulVec u i ≠ b i}

/-- The points of `K ^ d` lying on every hyperplane indexed by `B`. -/
def meeting (a : ι → (Fin d → K)) (b : ι → K) (B : Finset ι) : Finset (Fin d → K) :=
  {u | ∀ i ∈ B, (Matrix.of a).mulVec u i = b i}

/-- Inclusion-exclusion: avoiding points number `∑ (-1)^|B| * #(meeting a b B)` over all `B`. -/
theorem card_avoiding_eq_sum [Fintype ι] (a : ι → (Fin d → K)) (b : ι → K) :
    ((avoiding a b).card : ℤ)
      = ∑ B ∈ (univ : Finset ι).powerset, (-1) ^ B.card * ((meeting a b B).card : ℤ) := by
  set S : ι → Finset (Fin d → K) := fun i => {u | (Matrix.of a).mulVec u i = b i} with hS
  have hA : avoiding a b = univ.inf fun i => (S i)ᶜ := by
    ext u
    simp [avoiding, hS, Finset.mem_inf]
  have hM : ∀ B, meeting a b B = B.inf S := by
    intro B
    ext u
    simp [meeting, hS, Finset.mem_inf]
  rw [hA, Finset.inclusion_exclusion_card_inf_compl]
  exact Finset.sum_congr rfl fun B _ => by rw [hM]

/-- The points on all hyperplanes of `B`: `card K ^ (d - rank)` if consistent, else none. -/
theorem card_meeting (a : ι → (Fin d → K)) (b : ι → K) (B : Finset ι) :
    (meeting a b B).card = if (fun i : B => b i) ∈ Set.range (Matrix.of fun i : B => a i).mulVecLin
      then Fintype.card K ^ (d - (Matrix.of fun i : B => a i).rank) else 0 := by
  classical
  set A : Matrix B (Fin d) K := Matrix.of fun i : B => a i with hA
  set bB : B → K := fun i => b i with hbB
  have hmem : ∀ u : Fin d → K, u ∈ meeting a b B ↔ A.mulVec u = bB := by
    intro u
    simp only [meeting, Finset.mem_filter, Finset.mem_univ, true_and, hA, hbB]
    constructor
    · intro h; funext i; exact h i i.2
    · intro h i hi
      have := congrFun h ⟨i, hi⟩
      simpa [Matrix.mulVec, Matrix.of_apply] using this
  have hcard : (meeting a b B).card = Nat.card (SolSet A bB) := by
    have e : SolSet A bB ≃ {u : Fin d → K // u ∈ meeting a b B} :=
      { toFun := fun u => ⟨u.1, (hmem u.1).mpr u.2⟩
        invFun := fun u => ⟨u.1, (hmem u.1).mp u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  by_cases hb : bB ∈ Set.range A.mulVecLin
  · rw [hcard, card_solSet A bB hb]
    simp [hb]
  · have hempty : IsEmpty (SolSet A bB) := Internal.solSet_isEmpty A bB hb
    have hzero : Nat.card (SolSet A bB) = 0 := by
      have := hempty
      simp
    rw [hcard, hzero]
    simp [hb]

namespace Internal

/-- Adjoining an equation that is a combination of those indexed by `B` keeps `meeting`. -/
private theorem meeting_insert_eq [DecidableEq ι] (a : ι → (Fin d → K)) (b : ι → K)
    {B : Finset ι} {e : ι} (c : ι → K) (ha : ∀ j, a e j = ∑ i ∈ B, c i * a i j)
    (hb : b e = ∑ i ∈ B, c i * b i) : meeting a b (insert e B) = meeting a b B := by
  ext u
  simp only [meeting, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h i hi
    exact h i (Or.inr hi)
  · intro h i hi
    rcases hi with rfl | hi
    · have hdot : (Matrix.of a).mulVec u i = ∑ k ∈ B, c k * (Matrix.of a).mulVec u k := by
        simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [ha j, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      rw [hdot, Finset.sum_congr rfl fun k hk => by rw [h k hk], ← hb]
    · exact h i hi

end Internal

end InclusionExclusion

section Circuits

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*}

/-- A subfamily is dependent when some nonzero combination kills both normals and offsets. -/
def IsDep (a : ι → (Fin d → K)) (b : ι → K) (C : Finset ι) : Prop :=
  ∃ lam : ι → K, (∃ i ∈ C, lam i ≠ 0) ∧ (∀ j, ∑ i ∈ C, lam i * a i j = 0) ∧
    ∑ i ∈ C, lam i * b i = 0

/-- A circuit is a minimal dependent subfamily. -/
def IsCircuit (a : ι → (Fin d → K)) (b : ι → K) (C : Finset ι) : Prop :=
  IsDep a b C ∧ ∀ D ⊂ C, ¬ IsDep a b D

/-- A dependent subfamily contains a circuit. -/
theorem exists_circuit_of_isDep (a : ι → (Fin d → K)) (b : ι → K) :
    ∀ D : Finset ι, IsDep a b D → ∃ C ⊆ D, IsCircuit a b C := by
  classical
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
      intro hD
      by_cases hmin : ∀ E ⊂ D, ¬ IsDep a b E
      · exact ⟨D, Finset.Subset.refl D, hD, hmin⟩
      · obtain ⟨E, hED, hE⟩ : ∃ E, E ⊂ D ∧ IsDep a b E := by
          by_contra hcon
          exact hmin fun E hE hdepE => hcon ⟨E, hE, hdepE⟩
        obtain ⟨C, hCE, hC⟩ := ih E hED hE
        exact ⟨C, hCE.trans hED.subset, hC⟩

namespace Internal

/-- Every member of a circuit carries a nonzero coefficient in a vanishing combination. -/
private theorem coeff_ne_zero_of_isCircuit {a : ι → (Fin d → K)} {b : ι → K}
    {C : Finset ι} (hC : IsCircuit a b C) {lam : ι → K} (hlam : (∃ i ∈ C, lam i ≠ 0) ∧
      (∀ j, ∑ i ∈ C, lam i * a i j = 0) ∧ ∑ i ∈ C, lam i * b i = 0) {e : ι} (he : e ∈ C) :
    lam e ≠ 0 := by
  classical
  obtain ⟨⟨i0, hi0C, hi0⟩, ha, hb⟩ := hlam
  intro h
  refine hC.2 (C.erase e) (Finset.erase_ssubset he) ⟨lam, ⟨i0, ?_, hi0⟩, ?_, ?_⟩
  · exact Finset.mem_erase.mpr ⟨fun hEq => hi0 (hEq ▸ h), hi0C⟩
  · intro j
    rw [Finset.sum_erase _ (by simp [h])]
    exact ha j
  · rw [Finset.sum_erase _ (by simp [h])]
    exact hb

/-- If a circuit `C` has `C.erase e ⊆ B`, adjoining `e` to `B` keeps `meeting`. -/
private theorem meeting_insert_eq_of_circuit [Fintype K] [DecidableEq K] [DecidableEq ι]
    (a : ι → (Fin d → K)) (b : ι → K)
    {C : Finset ι} {e : ι} (hC : IsCircuit a b C) (he : e ∈ C) {B : Finset ι}
    (hsub : C.erase e ⊆ B) : meeting a b (insert e B) = meeting a b B := by
  obtain ⟨lam, hne, ha, hb⟩ := hC.1
  have hlame : lam e ≠ 0 := coeff_ne_zero_of_isCircuit hC ⟨hne, ha, hb⟩ he
  set c : ι → K := fun i => if i ∈ C.erase e then -(lam i / lam e) else 0 with hc
  have hsplit : ∀ f : ι → K, ∑ i ∈ C, lam i * f i
      = lam e * f e + ∑ i ∈ C.erase e, lam i * f i := by
    intro f
    exact (Finset.add_sum_erase C (fun i => lam i * f i) he).symm
  have hcsum : ∀ f : ι → K, ∑ i ∈ B, c i * f i = ∑ i ∈ C.erase e, c i * f i := by
    intro f
    refine (Finset.sum_subset hsub ?_).symm
    intro i _ hiC
    have hci : c i = 0 := by
      simp only [hc]
      exact ite_eq_right_iff.mpr fun h => absurd h hiC
    rw [hci, zero_mul]
  have hkey : ∀ f : ι → K, (∑ i ∈ C, lam i * f i = 0) → f e = ∑ i ∈ B, c i * f i := by
    intro f hf
    have h1 : lam e * f e = -∑ i ∈ C.erase e, lam i * f i := by
      have := hsplit f
      rw [hf] at this
      linear_combination -this
    have h2 : f e = ∑ i ∈ C.erase e, (-(lam i / lam e)) * f i := by
      refine mul_left_cancel₀ hlame ?_
      rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [hcsum f, h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hci : c i = -(lam i / lam e) := by
      simp only [hc]
      exact ite_eq_left_iff.mpr fun hnot => absurd hi hnot
    rw [hci]
  refine meeting_insert_eq a b c (fun j => hkey (fun i => a i j) (ha j)) (hkey b hb)

end Internal

end Circuits

section Pairing

variable {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommGroup M]

namespace Internal

/-- Toggling one element: `insert` it when absent, `erase` it when present. -/
private def toggle (e : ι) (B : Finset ι) : Finset ι := if e ∈ B then B.erase e else insert e B

/-- Toggling an element twice gives back the set. -/
private theorem toggle_toggle (e : ι) (B : Finset ι) : toggle e (toggle e B) = B := by
  unfold toggle
  by_cases h : e ∈ B
  · have h1 : e ∉ B.erase e := Finset.notMem_erase e B
    simp [h, h1, Finset.insert_erase h]
  · have h1 : e ∈ insert e B := Finset.mem_insert_self e B
    simp [h, h1, Finset.erase_insert h]

/-- Toggling an element changes the set. -/
private theorem toggle_ne (e : ι) (B : Finset ι) : toggle e B ≠ B := by
  unfold toggle
  by_cases h : e ∈ B
  · rw [ite_eq_left_iff.mpr fun hnot => absurd h hnot]
    intro hEq
    have hmem : e ∈ B.erase e := by rw [hEq]; exact h
    exact (Finset.notMem_erase e B) hmem
  · rw [ite_eq_right_iff.mpr fun hyes => absurd hyes h]
    intro hEq
    have hmem : e ∈ B := by rw [← hEq]; exact Finset.mem_insert_self e B
    exact h hmem

/-- Toggling an element flips the sign `(-1) ^ |B|`. -/
private theorem card_toggle_neg_one_pow (e : ι) (B : Finset ι) :
    ((-1 : ℤ)) ^ (toggle e B).card = -((-1 : ℤ) ^ B.card) := by
  unfold toggle
  by_cases h : e ∈ B
  · have hcard : (B.erase e).card = B.card - 1 := Finset.card_erase_of_mem h
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨e, h⟩
    obtain ⟨k, hk⟩ : ∃ k, B.card = k + 1 := ⟨B.card - 1, by omega⟩
    rw [ite_eq_left_iff.mpr fun hnot => absurd h hnot, hcard, hk]
    simp [pow_succ]
  · have hcard : (insert e B).card = B.card + 1 := Finset.card_insert_of_notMem h
    rw [ite_eq_right_iff.mpr fun hyes => absurd hyes h, hcard]
    simp [pow_succ]

/-- An alternating sum over a toggle-closed family with toggle-invariant weights vanishes. -/
private theorem sum_alternating_eq_zero_of_toggle {S : Finset (Finset ι)} {e : ι}
    {w : Finset ι → M} (hS : ∀ B ∈ S, toggle e B ∈ S) (hw : ∀ B ∈ S, w (toggle e B) = w B) :
    ∑ B ∈ S, ((-1 : ℤ) ^ B.card) • w B = 0 := by
  refine Finset.sum_involution (fun B _ => toggle e B) (fun B hB => ?_) (fun B _ _ => ?_)
    (fun B hB => hS B hB) (fun B _ => toggle_toggle e B)
  · rw [hw B hB, card_toggle_neg_one_pow e B, neg_smul, add_neg_cancel]
  · exact toggle_ne e B

end Internal

end Pairing

section Whitney

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} {ι : Type*} [Fintype ι]
  [LinearOrder ι]

/-- `x` is the least member of a circuit whose other members all lie in `B`. -/
def IsBrokenMin (a : ι → (Fin d → K)) (b : ι → K) (x : ι) (B : Finset ι) : Prop :=
  ∃ C : Finset ι, IsCircuit a b C ∧ x ∈ C ∧ (∀ y ∈ C, x ≤ y) ∧ C.erase x ⊆ B

/-- `B` is NBC: it contains no broken circuit, that is, no circuit minus its least member. -/
def IsNBC (a : ι → (Fin d → K)) (b : ι → K) (B : Finset ι) : Prop :=
  ∀ x, ¬ IsBrokenMin a b x B

omit [Fintype K] [DecidableEq K] [Fintype ι] in
/-- A subfamily containing no broken circuit is independent. -/
theorem not_isDep_of_isNBC (a : ι → (Fin d → K)) (b : ι → K) {B : Finset ι}
    (hB : IsNBC a b B) : ¬ IsDep a b B := by
  intro hdep
  obtain ⟨C, hCB, hC⟩ := exists_circuit_of_isDep a b B hdep
  obtain ⟨lam, ⟨i, hiC, _⟩, _, _⟩ := hC.1
  have hne : C.Nonempty := ⟨i, hiC⟩
  refine hB (C.min' hne) ⟨C, hC, C.min'_mem hne, fun y hy => C.min'_le y hy, ?_⟩
  exact fun z hz => hCB (Finset.mem_of_mem_erase hz)

namespace Internal

open Classical in
/-- The least members of the broken circuits in `B`. -/
private noncomputable def cand (a : ι → (Fin d → K)) (b : ι → K) (B : Finset ι) :
    Finset ι :=
  (univ : Finset ι).filter (fun x => IsBrokenMin a b x B)

omit [Fintype K] [DecidableEq K] in
open Classical in
/-- `B` has no candidate exactly when it contains no broken circuit. -/
private theorem cand_eq_empty_iff (a : ι → (Fin d → K)) (b : ι → K) (B : Finset ι) :
    cand a b B = ∅ ↔ IsNBC a b B := by
  constructor
  · intro h x hx
    have : x ∈ cand a b B := by simp [cand, hx]
    simp [h] at this
  · intro h
    ext x
    simp [cand, h x]

omit [Fintype ι] in
open Classical in
/-- Toggling a candidate keeps `meeting`: it completes a circuit already present. -/
private theorem meeting_toggle_eq (a : ι → (Fin d → K)) (b : ι → K) {x : ι}
    {B : Finset ι} (hx : IsBrokenMin a b x B) : meeting a b (toggle x B) = meeting a b B := by
  obtain ⟨C, hC, hxC, hmin, hsub⟩ := hx
  unfold toggle
  by_cases hxB : x ∈ B
  · rw [ite_eq_left_iff.mpr fun hnot => absurd hxB hnot]
    have hsub' : C.erase x ⊆ B.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hsub hy⟩
    have hins := meeting_insert_eq_of_circuit a b hC hxC hsub'
    rw [Finset.insert_erase hxB] at hins
    exact hins.symm
  · rw [ite_eq_right_iff.mpr fun hyes => absurd hyes hxB]
    exact meeting_insert_eq_of_circuit a b hC hxC hsub

omit [Fintype K] [DecidableEq K] in
open Classical in
/-- The largest candidate of `B` is also the largest candidate of the toggled set. -/
private theorem cand_max_toggle (a : ι → (Fin d → K)) (b : ι → K) {B : Finset ι}
    {x : ι} (hxmax : (cand a b B).max = (x : WithBot ι)) :
    (cand a b (toggle x B)).max = (x : WithBot ι) := by
  have hxc : x ∈ cand a b B := Finset.mem_of_max hxmax
  have hxB : IsBrokenMin a b x B := by simpa [cand] using hxc
  obtain ⟨C, hC, hxC, hmin, hsub⟩ := hxB
  have hle : ∀ y ∈ cand a b B, y ≤ x := fun y hy => Finset.le_max_of_eq hy hxmax
  unfold toggle
  by_cases hmem : x ∈ B
  · rw [ite_eq_left_iff.mpr fun hnot => absurd hmem hnot]
    have hxcand : x ∈ cand a b (B.erase x) := by
      have hsub' : C.erase x ⊆ B.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hsub hy⟩
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C, hC, hxC, hmin, hsub'⟩
    refine le_antisymm ?_ (Finset.le_max hxcand)
    refine Finset.max_le fun y hy => ?_
    have hy' : y ∈ cand a b B := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨D, hD, hyD, hymin, hDsub⟩ := hy
      exact ⟨D, hD, hyD, hymin, fun z hz => Finset.mem_of_mem_erase (hDsub hz)⟩
    exact WithBot.coe_le_coe.mpr (hle y hy')
  · rw [ite_eq_right_iff.mpr fun hyes => absurd hyes hmem]
    have hxcand : x ∈ cand a b (insert x B) := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C, hC, hxC, hmin, fun z hz => Finset.mem_insert_of_mem (hsub hz)⟩
    refine le_antisymm ?_ (Finset.le_max hxcand)
    refine Finset.max_le fun y hy => ?_
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨D, hD, hyD, hymin, hDsub⟩ := hy
    by_contra hgt
    have hxy : x < y := by
      rcases lt_or_ge x y with h | h
      · exact h
      · exact absurd (WithBot.coe_le_coe.mpr h) hgt
    have hxD : x ∉ D := fun hxD => absurd (hymin x hxD) (not_le.mpr hxy)
    have hDsub' : D.erase y ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp (hDsub hz) with rfl | hzB
      · exact absurd (Finset.mem_of_mem_erase hz) hxD
      · exact hzB
    have hycand : y ∈ cand a b B := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨D, hD, hyD, hymin, hDsub'⟩
    exact absurd (hle y hycand) (not_le.mpr hxy)

omit [Fintype ι] [LinearOrder ι] in
/-- An independent consistent subfamily has normals of rank its size. -/
private theorem rank_eq_card_of_not_isDep (a : ι → (Fin d → K)) (b : ι → K)
    {B : Finset ι} (hB : ¬ IsDep a b B) (hcons : (meeting a b B).Nonempty) :
    (Matrix.of fun i : B => a i).rank = B.card := by
  classical
  obtain ⟨u, hu⟩ := hcons
  have hu' : ∀ i ∈ B, ∑ k, a i k * u k = b i := by
    have : ∀ i ∈ B, (Matrix.of a).mulVec u i = b i := by simpa [meeting] using hu
    intro i hi
    simpa [Matrix.mulVec, Matrix.of_apply, dotProduct] using this i hi
  have hindep : LinearIndependent K (fun i : B => a (i : ι)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    set lam : ι → K := fun j => if hj : j ∈ B then g ⟨j, hj⟩ else 0 with hlam
    have hlamB : ∀ (j : ι) (hj : j ∈ B), lam j = g ⟨j, hj⟩ := by
      intro j hj
      simp [hlam, hj]
    have hsum : ∀ k, ∑ j ∈ B, lam j * a j k = 0 := by
      intro k
      have hgk := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgk
      rw [← Finset.sum_coe_sort B (fun j => lam j * a j k)]
      rw [← hgk]
      exact Finset.sum_congr rfl fun j _ => by rw [hlamB (j : ι) j.2]
    refine hB ⟨lam, ⟨(i : ι), i.2, ?_⟩, hsum, ?_⟩
    · rw [hlamB (i : ι) i.2]
      simpa using hgi
    · have : ∑ j ∈ B, lam j * b j = ∑ j ∈ B, lam j * ∑ k, a j k * u k :=
        Finset.sum_congr rfl fun j hj => by rw [hu' j hj]
      rw [this]
      have hswap : ∑ j ∈ B, lam j * ∑ k, a j k * u k
          = ∑ k, (∑ j ∈ B, lam j * a j k) * u k := by
        calc ∑ j ∈ B, lam j * ∑ k, a j k * u k
            = ∑ j ∈ B, ∑ k, lam j * (a j k * u k) :=
              Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
          _ = ∑ k, ∑ j ∈ B, lam j * (a j k * u k) := Finset.sum_comm
          _ = ∑ k, (∑ j ∈ B, lam j * a j k) * u k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
      rw [hswap]
      exact Finset.sum_eq_zero fun k _ => by rw [hsum k, zero_mul]
  have hcard : (Matrix.of fun i : B => a i).rank
      = Module.finrank K (Submodule.span K
        (Set.range (Matrix.of fun i : B => a i).row)) := Matrix.rank_eq_finrank_span_row _
  rw [hcard]
  have hrow : (Matrix.of fun i : B => a i).row = fun i : B => a (i : ι) := rfl
  rw [hrow, finrank_span_eq_card hindep, Fintype.card_coe]

end Internal

open Classical in
/-- The avoiding points number `∑ (-1)^|B| * #(meeting a b B)` over the NBC sets `B`. -/
theorem card_avoiding_eq_nbc_sum (a : ι → (Fin d → K)) (b : ι → K) :
    ((avoiding a b).card : ℤ)
      = ∑ B ∈ (univ : Finset ι).powerset.filter (fun B => IsNBC a b B),
          (-1) ^ B.card * ((meeting a b B).card : ℤ) := by
  have hzero : ∑ B ∈ (univ : Finset ι).powerset.filter (fun B => ¬ IsNBC a b B),
      (-1 : ℤ) ^ B.card * ((meeting a b B).card : ℤ) = 0 := by
    set s := (univ : Finset ι).powerset.filter (fun B : Finset ι => ¬ IsNBC a b B) with hs
    have hmaps : ∀ B ∈ s, (Internal.cand a b B).max ∈ (univ : Finset (WithBot ι)) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_eq_zero fun y _ => ?_
    cases y with
    | bot =>
        refine Finset.sum_eq_zero fun B hB => ?_
        rw [Finset.mem_filter] at hB
        obtain ⟨hBs, hBbot⟩ := hB
        rw [hs, Finset.mem_filter] at hBs
        have hne : Internal.cand a b B ≠ ∅ := fun h =>
          hBs.2 ((Internal.cand_eq_empty_iff a b B).mp h)
        exact absurd (Finset.max_eq_bot.mp hBbot) hne
    | coe x =>
        have hclosed : ∀ B ∈ s.filter (fun B => (Internal.cand a b B).max = (x : WithBot ι)),
            Internal.toggle x B ∈
              s.filter (fun B => (Internal.cand a b B).max = (x : WithBot ι)) := by
          intro B hB
          rw [Finset.mem_filter] at hB
          obtain ⟨hBs, hBx⟩ := hB
          have hxt := Internal.cand_max_toggle a b hBx
          refine Finset.mem_filter.mpr ⟨?_, hxt⟩
          rw [hs, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          intro hnbc
          have : Internal.cand a b (Internal.toggle x B) = ∅ :=
            (Internal.cand_eq_empty_iff a b _).mpr hnbc
          rw [this] at hxt
          simp at hxt
        have hweight : ∀ B ∈ s.filter (fun B => (Internal.cand a b B).max = (x : WithBot ι)),
            ((meeting a b (Internal.toggle x B)).card : ℤ) = ((meeting a b B).card : ℤ) := by
          intro B hB
          rw [Finset.mem_filter] at hB
          have hxc : x ∈ Internal.cand a b B := Finset.mem_of_max hB.2
          have hxB : IsBrokenMin a b x B := by simpa [Internal.cand] using hxc
          rw [Internal.meeting_toggle_eq a b hxB]
        have := Internal.sum_alternating_eq_zero_of_toggle (S := s.filter
          (fun B => (Internal.cand a b B).max = (x : WithBot ι))) (e := x)
          (w := fun B => ((meeting a b B).card : ℤ)) hclosed hweight
        simpa [zsmul_eq_mul] using this
  rw [card_avoiding_eq_sum a b, ← Finset.sum_filter_add_sum_filter_not
    ((univ : Finset ι).powerset) (fun B => IsNBC a b B), hzero, add_zero]

open Classical in
/-- The avoiding points number `∑ (-1)^|B| * card K ^ (d - |B|)` over consistent NBC sets `B`. -/
theorem card_avoiding_eq_nbc_pow (a : ι → (Fin d → K)) (b : ι → K) :
    ((avoiding a b).card : ℤ)
      = ∑ B ∈ (univ : Finset ι).powerset.filter
          (fun B => IsNBC a b B ∧ (meeting a b B).Nonempty),
            (-1) ^ B.card * (Fintype.card K : ℤ) ^ (d - B.card) := by
  rw [card_avoiding_eq_nbc_sum a b]
  have hfilter : (univ : Finset ι).powerset.filter
      (fun B => IsNBC a b B ∧ (meeting a b B).Nonempty)
      = ((univ : Finset ι).powerset.filter (fun B => IsNBC a b B)).filter
        (fun B => (meeting a b B).Nonempty) := by rw [Finset.filter_filter]
  rw [hfilter]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hnbc : IsNBC a b B := (Finset.mem_filter.mp hB).2
  by_cases hcons : (meeting a b B).Nonempty
  · have hrank := Internal.rank_eq_card_of_not_isDep a b (not_isDep_of_isNBC a b hnbc) hcons
    have hcardB := card_meeting a b B
    obtain ⟨u, hu⟩ := hcons.exists_mem
    have hmemrange : (fun i : B => b i) ∈ Set.range (Matrix.of fun i : B => a i).mulVecLin := by
      refine ⟨u, ?_⟩
      funext i
      have hmeet : ∀ i ∈ B, (Matrix.of a).mulVec u i = b i := by simpa [meeting] using hu
      simpa [Matrix.mulVec, Matrix.of_apply, dotProduct] using hmeet (i : ι) i.2
    have hif : (if (fun i : B => b i) ∈ Set.range (Matrix.of fun i : B => a i).mulVecLin then
          Fintype.card K ^ (d - (Matrix.of fun i : B => a i).rank) else 0)
        = Fintype.card K ^ (d - (Matrix.of fun i : B => a i).rank) :=
      ite_eq_left_iff.mpr fun hnot => absurd hmemrange hnot
    have hifr : (if (meeting a b B).Nonempty then
          ((-1 : ℤ)) ^ B.card * (Fintype.card K : ℤ) ^ (d - B.card) else 0)
        = (-1 : ℤ) ^ B.card * (Fintype.card K : ℤ) ^ (d - B.card) :=
      ite_eq_left_iff.mpr fun hnot => absurd hcons hnot
    rw [hcardB, hif, hrank, hifr]
    push_cast
    ring
  · have hempty : meeting a b B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcons
    simp [hempty]

end Whitney

end AffineArrangement
