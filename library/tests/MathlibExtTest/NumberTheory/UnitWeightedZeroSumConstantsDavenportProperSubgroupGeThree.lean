/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsDavenportProperSubgroupGeThree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weighted zero-sum free pairs for a proper subgroup of the units of a field: tests

With the trivial subgroup of $\mathbb{Q}^\times$ as the weights, some pair of rationals has no
weighted zero-sum subsequence. With all of $\mathbb{Q}^\times$, which is not a proper subgroup,
every pair of rationals has one.
-/

namespace MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsDavenportProperSubgroupGeThree

-- The trivial subgroup of `ℚˣ` is proper: it does not contain `-1`.
private theorem bot_ne_top_rat : (⊥ : Subgroup ℚˣ) ≠ ⊤ := by
  intro h
  have h1 : (-1 : ℚˣ) ∈ (⊥ : Subgroup ℚˣ) := h ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at h1
  have h2 : ((-1 : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) := by rw [h1]
  rw [Units.val_neg, Units.val_one] at h2
  exact absurd h2 (by decide)

-- With weight `1` only, some pair of rationals has no weighted zero-sum subsequence.
example : ∃ x : Fin 2 → ℚ, ¬ ∃ I : Finset (Fin 2), I.Nonempty ∧ ∃ a : Fin 2 → ℚ,
    (∀ i ∈ I, a i ∈ ((↑) : ℚˣ → ℚ) '' (⊥ : Subgroup ℚˣ)) ∧ ∑ i ∈ I, a i • x i = 0 := by
  by_contra! h
  exact MetaMathlibExt.davenport_proper_subgroup_ge_three ⊥ bot_ne_top_rat ⟨by norm_num, h⟩

-- With every nonzero rational as a weight, every pair of rationals has a weighted zero-sum
-- subsequence, so the subgroup must be proper.
example (x : Fin 2 → ℚ) : ∃ I : Finset (Fin 2), I.Nonempty ∧ ∃ a : Fin 2 → ℚ,
    (∀ i ∈ I, a i ∈ ((↑) : ℚˣ → ℚ) '' (⊤ : Subgroup ℚˣ)) ∧ ∑ i ∈ I, a i • x i = 0 := by
  by_cases h0 : x 0 = 0
  · exact ⟨{0}, Finset.singleton_nonempty _, fun _ => 1,
      fun _ _ => ⟨1, Subgroup.mem_top _, Units.val_one⟩, by simp [h0]⟩
  by_cases h1 : x 1 = 0
  · exact ⟨{1}, Finset.singleton_nonempty _, fun _ => 1,
      fun _ _ => ⟨1, Subgroup.mem_top _, Units.val_one⟩, by simp [h1]⟩
  refine ⟨Finset.univ, Finset.univ_nonempty, ![x 1, -x 0], fun i _ => ?_, ?_⟩
  · fin_cases i
    · exact ⟨Units.mk0 (x 1) h1, Subgroup.mem_top _, rfl⟩
    · exact ⟨Units.mk0 (-x 0) (neg_ne_zero.mpr h0), Subgroup.mem_top _, rfl⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring

end MathlibExtTest.NumberTheory.UnitWeightedZeroSumConstantsDavenportProperSubgroupGeThree
