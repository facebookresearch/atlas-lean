/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.KarrDomain
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-! # Tests for `CSLibExt.Languages.StaticAnalysis.KarrDomain` -/

open Matrix Cslib.StaticAnalysis

namespace CSLibExtTest.Languages.StaticAnalysis.KarrDomain

/-! ### A line of `ℚ²` -/

-- The line `x₀ + x₁ = 1` of `ℚ²` is the solution set of a one-equation system.
example : {x : Fin 2 → ℚ | x 0 + x 1 = 1} ∈ karrDomain ℚ 2 := by
  refine Or.inr ⟨1, !![1, 1], ![1], ?_, ⟨![1, 0], by simp⟩⟩
  ext x
  simp [dotProduct, Fin.sum_univ_two, funext_iff]

-- The same line, as the affine subspace through `(1, 0)` with direction spanned by `(-1, 1)`.
example : ∃ V : AffineSubspace ℚ (Fin 2 → ℚ), (V : Set (Fin 2 → ℚ)) = {x | x 0 + x 1 = 1} := by
  have h : {x : Fin 2 → ℚ | x 0 + x 1 = 1} ∈ karrDomain ℚ 2 := by
    refine Or.inr ⟨1, !![1, 1], ![1], ?_, ⟨![1, 0], by simp⟩⟩
    ext x
    simp [dotProduct, Fin.sum_univ_two, funext_iff]
  rw [karrDomain_eq_range_coe] at h
  exact h

/-! ### The abstraction of two points is the line through them -/

-- `α {(1, 0), (0, 1)}` is the line `x₀ + x₁ = 1`.
example : (affineSpan ℚ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) =
    {x | x 0 + x 1 = 1} := by
  obtain ⟨L, hL⟩ : ∃ V : AffineSubspace ℚ (Fin 2 → ℚ),
      (V : Set (Fin 2 → ℚ)) = {x | x 0 + x 1 = 1} := by
    have h : {x : Fin 2 → ℚ | x 0 + x 1 = 1} ∈ karrDomain ℚ 2 := by
      refine Or.inr ⟨1, !![1, 1], ![1], ?_, ⟨![1, 0], by simp⟩⟩
      ext x
      simp [dotProduct, Fin.sum_univ_two, funext_iff]
    rw [karrDomain_eq_range_coe] at h
    exact h
  apply Set.Subset.antisymm
  · -- The line is an affine subspace containing both points.
    rw [← hL]
    refine (galoisInsertion_affineSpan.1.1 _ _).2 ?_
    rw [hL]
    intro p hp
    rcases hp with rfl | rfl <;> simp
  · -- A point of the line is `(1 - t) (1, 0) + t (0, 1)` with `t = x₁`.
    intro x hx
    have hx' : x = AffineMap.lineMap ![1, 0] ![0, 1] (x 1) := by
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module]
        rw [Set.mem_ofPred_eq] at hx
        linarith
      · simp [AffineMap.lineMap_apply_module]
    rw [hx']
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-! ### Bottom and top -/

example : (∅ : Set (Fin 2 → ℚ)) ∈ karrDomain ℚ 2 ∧ Set.univ ∈ karrDomain ℚ 2 :=
  empty_mem_karrDomain_and_univ_mem

-- `α ∅ = ⊥`, whose concretization is empty.
example : ((affineSpan ℚ (∅ : Set (Fin 2 → ℚ)) : AffineSubspace ℚ (Fin 2 → ℚ)) :
    Set (Fin 2 → ℚ)) = ∅ := by
  rw [galoisInsertion_affineSpan.2.1, AffineSubspace.bot_coe]

-- `γ ⊤ = ℚ²`, and the abstraction of `ℚ²` is `⊤`.
example : affineSpan ℚ (Set.univ : Set (Fin 2 → ℚ)) = ⊤ :=
  AffineSubspace.span_univ ℚ _ _

/-! ### Meet by stacking, and an inconsistent row -/

example (x : Fin 2 → ℚ) (hx : x ∈ {x | fromRows !![1, 1] !![1, -1] *ᵥ x = Sum.elim ![1] ![0]}) :
    x ∈ {x : Fin 2 → ℚ | !![1, 1] *ᵥ x = ![1]} := by
  rw [setOf_mulVec_eq_inter_setOf_mulVec] at hx
  exact hx.1

-- The augmented matrix `[0 0 | 1]` is in reduced row echelon form, and its system `0 = 1` has
-- no solution.
example : {x : Fin 2 → ℚ | (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) ℚ).submatrix id Fin.castSucc *ᵥ x =
    (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) ℚ).col (Fin.last 2)} = ∅ := by
  have hlead : (!![0, 0, 1] : Matrix (Fin 1) (Fin 3) ℚ).IsLeadingEntry 0 (Fin.last 2) := by
    refine ⟨fun j hj => ?_, by simp⟩
    fin_cases j <;> simp_all [Fin.lt_def]
  refine (setOf_mulVec_eq_empty_iff_isLeadingEntry_last _ ⟨?_, ?_, ?_⟩).2 ⟨0, hlead⟩
  · intro i₁ i₂ hi
    exact absurd hi (by fin_cases i₁; fin_cases i₂; simp)
  · intro i c hc
    fin_cases i
    have := hc.unique hlead
    subst this
    simp
  · intro i₁ i₂ c hi
    exact absurd hi (by fin_cases i₁; fin_cases i₂; simp)

end CSLibExtTest.Languages.StaticAnalysis.KarrDomain
