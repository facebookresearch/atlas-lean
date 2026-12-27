/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EigenvalueSensitivity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Sensitivity at a simple zero eigenvalue of a nonsymmetric matrix -/

open Matrix Polynomial Filter Topology
open WantedExt.Biology.Ecology.EigenvalueSensitivityWanted

-- The unnormalised vectors pair to 2. Perturbing the lower left entry gives slope −2,
-- whereas perturbing the upper right entry leaves the eigenvalue stationary.
example :
    let a : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![0, 1]]
    ∃ Λ : (Fin 2 → Fin 2 → ℝ) → ℝ, Λ a = 0 ∧ DifferentiableAt ℝ Λ a ∧
      (∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0) ∧
      fderiv ℝ Λ a (Pi.single 1 (Pi.single 0 (1 : ℝ))) = -2 ∧
      fderiv ℝ Λ a (Pi.single 0 (Pi.single 1 (1 : ℝ))) = 0 := by
  intro a
  have hp : (Matrix.of a).charpoly = X ^ 2 - X := by
    simp [charpoly_fin_two, trace, Fin.sum_univ_two, det_fin_two, a]
  have hs : IsSimpleEigenvalue a 0 := by
    have hne := (Matrix.of a).charpoly_monic.ne_zero
    have hr : (Matrix.of a).charpoly.IsRoot 0 := by simp [hp, IsRoot]
    apply le_antisymm
    · rw [← not_lt, one_lt_rootMultiplicity_iff_isRoot hne]
      simp [hp, IsRoot]
    · exact (rootMultiplicity_pos hne).mpr hr
  obtain ⟨Λ, hΛ, hd, hr, he⟩ := (eigenvalue_sensitivity a 0 hs ![1, 0] ![2, -4]
    (Function.ne_iff.mpr ⟨0, by norm_num⟩) (Function.ne_iff.mpr ⟨0, by norm_num⟩)
    (by ext i; fin_cases i <;> simp [mulVec, dotProduct, a, Fin.sum_univ_two])
    (by ext i; fin_cases i <;> norm_num [vecMul, dotProduct, a, Fin.sum_univ_two])).2
  refine ⟨Λ, hΛ, hd, hr, ?_, ?_⟩ <;> rw [he] <;> norm_num [dotProduct, Fin.sum_univ_two]
