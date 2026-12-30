/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

/-!
# Cayley's formula

The complete graph on `n` vertices has `n^(n-2)` spanning trees.
-/

/-! ## Rooted forests with a prescribed root set

Parent maps on `U` with root set `R ⊆ U`, counted by deleting one root at a time. The random
out-degree-one graphs of `MathlibExt.Probability.ScottishBook38` use this count. -/

/-- Rooted forests on `U` with root set `R`, as parent maps `f : α → α`.
(a) `f` fixes everything outside `U \ R`; (b) `f` maps `U \ R` into `U`;
(c) a rank function strictly decreases along `f` on `U \ R` (acyclicity). -/
private noncomputable def acyclicMaps {α : Type*} [Fintype α] [DecidableEq α]
    (U R : Finset α) : Finset (α → α) := by
  classical
  exact Finset.univ.filter fun f : α → α =>
    ((∀ x : α, x ∉ U \ R → f x = x) ∧
     (∀ x : α, x ∈ U \ R → f x ∈ U) ∧
     (∃ h : α → ℕ, ∀ x : α, x ∈ U \ R → h (f x) < h x))

/-- Membership in `acyclicMaps`. -/
private theorem mem_acyclicMaps {α : Type*} [Fintype α] [DecidableEq α]
    {U R : Finset α} {f : α → α} :
    f ∈ acyclicMaps U R ↔
      ((∀ x : α, x ∉ U \ R → f x = x) ∧
       (∀ x : α, x ∈ U \ R → f x ∈ U) ∧
       (∃ h : α → ℕ, ∀ x : α, x ∈ U \ R → h (f x) < h x)) := by
  simp [acyclicMaps]

/-- If `U \ R = ∅` then there is exactly one parent map (`id`). -/
private theorem card_acyclicMaps_of_sdiff_empty {α : Type*} [Fintype α] [DecidableEq α]
    {U R : Finset α} (h : U \ R = ∅) : (acyclicMaps U R).card = 1 :=
  Finset.card_eq_one.mpr ⟨id, by ext f; simp [mem_acyclicMaps, h, funext_iff]⟩

/-- With an empty root set on a nonempty `U`, no parent map is acyclic. -/
private theorem acyclicMaps_empty_root_eq_empty {α : Type*} [Fintype α] [DecidableEq α]
    {U : Finset α} (hne : U.Nonempty) : acyclicMaps U ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨-, hb, h, hh⟩ := mem_acyclicMaps.mp hf
  simp only [Finset.sdiff_empty] at hb hh
  obtain ⟨x, hx, hmin⟩ := U.exists_min_image h hne
  exact (hh x hx).not_ge (hmin _ (hb x hx))

/-- **Deleting a root.** If `R ⊆ U` and `r ∈ R`, the parent maps on `U` with root set `R` under
which `r` has the set of children `S ⊆ U \ R` match the parent maps on `U.erase r` with root set
`R.erase r ∪ S`: each child becomes a root. Their number is therefore the sum over all `S`. -/
private theorem card_acyclicMaps_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {U R : Finset α} (hRU : R ⊆ U) {r : α} (hrR : r ∈ R) :
    (acyclicMaps U R).card =
      ∑ S ∈ (U \ R).powerset, (acyclicMaps (U.erase r) ((R.erase r) ∪ S)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => (U \ R).filter (f · = r))
    (t := (U \ R).powerset) fun f _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  have hmem (x : α) : x ∈ U.erase r \ (R.erase r ∪ S) ↔ x ∈ U \ R ∧ x ∉ S := by
    by_cases hx : x = r
    · simp [hx, hrR]
    · simp [hx, and_assoc]
  have hne (x : α) (hx : x ∈ U \ R) : x ≠ r := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hx).2 hrR
  refine Finset.card_nbij' (fun f => S.piecewise id f) (fun g => S.piecewise (fun _ => r) g)
    (fun f hf => ?_) (fun g hg => ?_) (fun f hf => ?_) (fun g hg => ?_)
  · obtain ⟨hfU, rfl⟩ := Finset.mem_filter.mp hf
    obtain ⟨ha, hb, h, hh⟩ := mem_acyclicMaps.mp hfU
    simp only [Finset.mem_coe, mem_acyclicMaps, hmem]
    refine ⟨fun x hx => ?_, fun x hx => ?_, h, fun x hx => ?_⟩
    · by_cases hxS : x ∈ (U \ R).filter (f · = r)
      · exact Finset.piecewise_eq_of_mem _ _ _ hxS
      · exact (Finset.piecewise_eq_of_notMem _ _ _ hxS).trans (ha x fun h => hx ⟨h, hxS⟩)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx.2]
      exact Finset.mem_erase.mpr ⟨fun h => hx.2 (Finset.mem_filter.mpr ⟨hx.1, h⟩), hb x hx.1⟩
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx.2]
      exact hh x hx.1
  · obtain ⟨ha, hb, h, hh⟩ := mem_acyclicMaps.mp hg
    simp only [hmem] at ha hb hh
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_acyclicMaps]
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x => if x = r then 0 else h x + 1,
      fun x hx => ?_⟩, ?_⟩
    · exact (Finset.piecewise_eq_of_notMem _ _ _ fun h => hx (hS h)).trans (ha x fun h => hx h.1)
    · by_cases hxS : x ∈ S
      · simpa [hxS] using hRU hrR
      · simpa [hxS] using Finset.mem_of_mem_erase (hb x ⟨hx, hxS⟩)
    · by_cases hxS : x ∈ S
      · simp [hxS, hne x hx]
      · simpa [hxS, hne x hx, (Finset.mem_erase.mp (hb x ⟨hx, hxS⟩)).1] using hh x ⟨hx, hxS⟩
    · ext x
      by_cases hxS : x ∈ S
      · simpa [hxS] using hS hxS
      · simpa [hxS] using fun h₁ h₂ => (Finset.mem_erase.mp (hb x ⟨by simp [h₁, h₂], hxS⟩)).1
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hf
    ext x
    by_cases hx : x ∈ (U \ R).filter (f · = r)
    · simp [hx, (Finset.mem_filter.mp hx).2]
    · simp [hx]
  · ext x
    by_cases hx : x ∈ S
    · simp [hx, (mem_acyclicMaps.mp hg).1 x (by simp [hx])]
    · simp [hx]

/-- Abel-type binomial identity used by the root-deletion induction, for natural numbers `j` and
`x`, summed over the subsets of a finite set `s`. By induction on `s`. -/
private theorem abel_binomial_identity {α : Type*} (s : Finset α) (j x : ℕ) :
    (x + 1) * ∑ S ∈ s.powerset, (j + S.card) * x ^ (s.card - S.card)
      = (x + 1) ^ s.card * (j * (x + 1) + s.card) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [mul_comm]
  | insert a s ha ih =>
    have h₁ : ∑ S ∈ s.powerset, (j + S.card) * x ^ (s.card + 1 - S.card)
        = x * ∑ S ∈ s.powerset, (j + S.card) * x ^ (s.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Nat.sub_add_comm (Finset.card_le_card (Finset.mem_powerset.mp hS))]
      ring
    have h₂ : ∑ S ∈ s.powerset, (j + (insert a S).card) * x ^ (s.card + 1 - (insert a S).card)
        = ∑ S ∈ s.powerset, (j + 1 + S.card) * x ^ (s.card - S.card) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hS h),
        Nat.add_sub_add_right]
      ring
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, h₁, h₂, mul_add,
      mul_left_comm, ih, ih]
    ring

/-- **Forest count, closed form.** If `R ⊆ U`, the number of parent maps on `U` with root set `R`,
times `U.card`, is `R.card * U.card ^ (U.card - R.card)`. By induction on `U`. -/
private theorem card_acyclicMaps_mul {α : Type*} [Fintype α] [DecidableEq α]
    {U R : Finset α} (hRU : R ⊆ U) :
    (acyclicMaps U R).card * U.card = R.card * U.card ^ (U.card - R.card) := by
  induction U using Finset.strongInduction generalizing R with | H U ih =>
  obtain rfl | ⟨r, hrR⟩ := R.eq_empty_or_nonempty
  · obtain rfl | hne := U.eq_empty_or_nonempty
    · simp
    · simp [acyclicMaps_empty_root_eq_empty hne]
  have hUc := Finset.card_erase_add_one (hRU hrR)
  have hRc := Finset.card_erase_add_one hrR
  have hsc := Finset.card_sdiff_add_card_eq_card hRU
  obtain h0 | hpos := (U.erase r).card.eq_zero_or_pos
  · have hU : U.card = 1 := by omega
    have hR : R.card = 1 := by omega
    rw [card_acyclicMaps_of_sdiff_empty (Finset.card_eq_zero.mp (by omega)), hU, hR,
      Nat.sub_self, pow_zero]
  have hsum : (acyclicMaps U R).card * (U.erase r).card = ∑ S ∈ (U \ R).powerset,
      ((R.erase r).card + S.card) * (U.erase r).card ^ ((U \ R).card - S.card) := by
    rw [card_acyclicMaps_eq_sum hRU hrR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    have hSU : R.erase r ∪ S ⊆ U.erase r := by
      refine Finset.union_subset (Finset.erase_subset_erase r hRU) fun x hx => ?_
      obtain ⟨hxU, hxR⟩ := Finset.mem_sdiff.mp (hS hx)
      exact Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ hrR), hxU⟩
    rw [ih _ (Finset.erase_ssubset (hRU hrR)) hSU, Finset.card_union_of_disjoint
      (Finset.disjoint_sdiff.mono (Finset.erase_subset r R) hS)]
    congr 2
    omega
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have habel := abel_binomial_identity (U \ R) (R.erase r).card (U.erase r).card
  rw [← hsum] at habel
  rw [show U.card - R.card = (U \ R).card by omega, ← hUc, ← hRc, mul_right_comm, mul_comm, habel,
    show (U.erase r).card = (U \ R).card + (R.erase r).card by omega]
  ring

/-! ## Spanning trees of the complete graph

The matrix-tree theorem turns the count into the determinant of `n I - J` with one row and column
deleted, a value of the characteristic polynomial of a rank-one matrix. -/

/--
**Cayley's formula.** For every natural number $n \ge 2$, the complete graph on $n$ vertices has
exactly $n^{n-2}$ spanning trees.

Proves `Wanted` entry `cayley_formula`.

Source: A. Cayley, "A theorem on trees", Quarterly Journal of Pure and
Applied Mathematics 23 (1889), 376-378.
-/
theorem cayley_formula :
    ∀ {n : ℕ}, 2 ≤ n → numSpanningTrees (⊤ : _root_.SimpleGraph (Fin n)) = n ^ (n - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r : Fin (m + 2) := 0
  have h := kirchhoff_matrix_tree_lapMatrix (⊤ : SimpleGraph (Fin (m + 2))) r
  rw [SimpleGraph.lapMatrix_top, Fintype.card_fin] at h
  have hL (N : ℕ) : ((N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) - .of 1).submatrix
      (Subtype.val : {v // v ≠ r} → _) Subtype.val
      = Matrix.scalar _ (N : ℤ) - Matrix.vecMulVec 1 1 := by
    ext i j
    simp [Matrix.natCast_apply, Subtype.ext_iff]
  rw [hL, ← Matrix.eval_charpoly, Matrix.charpoly_vecMulVec] at h
  rw [← Nat.cast_inj (R := ℤ), ← h]
  simp
  ring

end MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
end
