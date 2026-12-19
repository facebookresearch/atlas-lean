/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.ContrastIdentifiability
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for identifiable event-related fMRI contrasts

For the nonzero design with rows `(1, 0, 1)` and `(0, 1, 1)`, the difference of the first two
coefficients is identifiable, while the first coefficient is not: `(1, 1, -1)` is a null direction
on which the first-coefficient contrast is nonzero. The tests use both directions of the criterion.

Source of the setting and of the block example, not of the general criterion: C. R. Pernet,
"Misconceptions in the use of the General Linear Model applied to functional MRI", Frontiers in
Neuroscience 8 (2014), Introduction, Equations (1)–(4), and "Model parameterization, parameter
estimates, and T-values", Figure 2, https://doi.org/10.3389/fnins.2014.00001.
-/

open scoped Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.ContrastIdentifiability

local notation "X" => (!![1, 0, 1; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ)

/-- Equal predictions determine the difference of the first two coefficients. -/
public theorem difference_identifiable : ∀ β γ : Fin 3 → ℝ, X *ᵥ β = X *ᵥ γ →
    (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ β = (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ γ := by
  apply (Matrix.contrastIdentifiable_iff_vanishes_on_kernel 2 3 X ![1, -1, 0]).mpr
  intro v hv
  have h₀ : v 0 + v 2 = 0 := by
    simpa [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] using congrFun hv 0
  have h₁ : v 1 + v 2 = 0 := by
    simpa [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] using congrFun hv 1
  simp [Matrix.vecHead, Matrix.vecTail, add_right_cancel (h₀.trans h₁.symm)]

/-- The null direction `(1, 1, -1)` prevents identification of the first coefficient. -/
public theorem firstCoefficient_not_identifiable : ¬ (∀ β γ : Fin 3 → ℝ, X *ᵥ β = X *ᵥ γ →
    (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ β = (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ γ) := by
  intro h
  have hv : X *ᵥ (![1, 1, -1] : Fin 3 → ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec]
  simpa using (Matrix.contrastIdentifiable_iff_vanishes_on_kernel 2 3 X ![1, 0, 0]).mp h
    ![1, 1, -1] hv

end MathlibExtTest.LinearAlgebra.Matrix.ContrastIdentifiability
