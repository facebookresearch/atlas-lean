/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import MathlibExt.Combinatorics.ConvexPositionHigherDimensionsErdosProblem651
import MathlibExt.Combinatorics.ConvexPosition3D.FractionCut
import MathlibExt.Combinatorics.ConvexPosition3D.SeparatedHullOrder
import MathlibExt.Combinatorics.ConvexPosition3D.WedgeSeparation
import Mathlib.Tactic.NormNum

/-!
# Examples of separated hulls and protecting wedges

The exterior points $1,2$ form a chain over the negative half-line. Three separated sign
patterns give a concrete noncollinear triple in three dimensions.
-/

public section

open MathlibExt.Combinatorics.ConvexPosition3D Set

private abbrev Point := ℝ × ℝ × ℝ

/-- **Three noncollinear points.** The points $(1,1,-1)$, $(-1,-1,-1)$ and $(-1,1,1)$
in real three-space are not collinear. -/
public theorem MathlibExtTest.three_sign_vectors_not_collinear :
    ¬ Collinear ℝ ({(1, 1, -1), (-1, -1, -1), (-1, 1, 1)} : Set (ℝ × ℝ × ℝ)) := by
  let f : Point →ᵃ[ℝ] ℝ := AffineMap.snd.comp AffineMap.snd
  let g : Point →ᵃ[ℝ] ℝ := AffineMap.fst
  let h : Point →ᵃ[ℝ] ℝ := AffineMap.fst.comp AffineMap.snd
  apply not_collinear_of_three_separators f g h (S := {(-1, 1, 1)}) <;> norm_num [f, g, h]

example : let p (i : Fin 2) := (1 : ℝ) + i.val
    ∃ o : PartialOrder (Fin 2),
      (∀ i j, o.le i j ↔ p i ∈ convexHull ℝ (insert (p j) (Iic 0))) ∧ o.le 0 1 ∧ ¬ o.le 1 0 := by
  intro p
  have hi : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (add_left_cancel hij : (i.val : ℝ) = j.val)
  let o := separatedHullOrder p (Iic 0) hi (AffineMap.id ℝ ℝ) 1
    (fun z hz ↦ lt_of_le_of_lt hz (by norm_num)) (fun i ↦ by simp [p])
  have hab : o.le 0 1 := by
    change (1 : ℝ) + (0 : Fin 2).val ∈ convexHull ℝ (insert (p 1) (Iic 0))
    apply segment_subset_convexHull (x := (0 : ℝ)) (y := p 1)
    · exact mem_insert_of_mem _ le_rfl
    · exact mem_insert _ _
    · rw [segment_eq_Icc (by norm_num [p])]
      norm_num [p]
  exact ⟨o, fun _ _ ↦ Iff.rfl, hab, fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (o.le_antisymm _ _ hab h)⟩

open scoped InnerProductSpace in
example (p : Fin 4 → Fin 24 → EuclideanSpace ℝ (Fin 3)) (gp : ∀ i, IsGeneralPosition ℝ 3 (p i)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ ∃ b : ℝ, ∀ i : Fin 4, if i < 2 then
      3 ≤ Fintype.card {j // ⟪v, p i j⟫_ℝ < b} else 3 ≤ Fintype.card {j // b < ⟪v, p i j⟫_ℝ} := by
  obtain ⟨v, hv, b, h⟩ := exists_fraction_cut (d := 3) (by decide) (fun _ ↦ 24) p
    (by decide) gp (fun i ↦ decide (i < 2))
  refine ⟨v, hv, b, fun i ↦ ?_⟩
  have hi := h i
  split <;> rename_i hs <;> simp only [hs, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true] at hi <;> omega

open MathlibExt.Combinatorics.ConvexPositionHigherDimensionsErdosProblem651Wanted

example : convexPositionThreshold 3 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro P _ _
  exact ⟨∅, Finset.empty_subset P, rfl, Subsingleton.convexIndependent _⟩

example : convexPositionThreshold 3 1 = 1 := by
  classical
  unfold convexPositionThreshold
  let U : Set ℕ := {m | ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), P.card = m →
    IsGeneralPosition ℝ 3 ((↑) : P → EuclideanSpace ℝ (Fin 3)) →
    ∃ S ⊆ P, S.card = 1 ∧ ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 3))}
  change sInf U = 1
  have h1 : 1 ∈ U := by
    intro P hP _
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hP
    exact ⟨{z}, Finset.Subset.rfl, Finset.card_singleton _, Subsingleton.convexIndependent _⟩
  refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.mpr ?_)
  intro h0
  have hz : 0 ∈ U := h0 ▸ Nat.sInf_mem ⟨1, h1⟩
  obtain ⟨S, hS, hn, _⟩ := hz ∅ rfl ((affineIndependent_of_subsingleton ℝ _).isGeneralPosition 3)
  simp [Finset.subset_empty.mp hS] at hn

-- Specialize the negation of the eventual exponential lower bound to base two.
private theorem exists_dimension_threshold_le_two_pow :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ N : ℕ, ∃ n ≥ N, (convexPositionThreshold k n : ℝ) ≤ (2 : ℝ) ^ n := by
  by_contra! h
  apply convexPositionThresholdExponential_refuted
  intro k hk
  obtain ⟨N, hN⟩ := h k hk
  refine ⟨1, zero_lt_one, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  simpa only [one_add_one_eq_two] using hN n hn
