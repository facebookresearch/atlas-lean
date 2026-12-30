/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.MultivariateGaussianFourthMoment
import MathlibExt.Probability.MatrixLaplaceTransform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the matrix fourth moment of a centered Gaussian vector
-/

namespace MathlibExtTest.Probability.Distributions.MultivariateGaussianFourthMoment

open MeasureTheory ProbabilityTheory Matrix

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {Λ : Matrix ι ι ℝ} {X : Ω → EuclideanSpace ℝ ι}

-- The matrix `x xᵀ B x xᵀ`.
private abbrev quartic (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  vecMulVec x x * B * vecMulVec x x

-- A positive definite `d × d` covariance matrix, with the Gaussian law itself as the measure.
example {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) (B : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.of fun i j => ∫ x, quartic B x i j ∂multivariateGaussian 0 Λ) =
      Λ * (B + Bᵀ) * Λ + (B * Λ).trace • Λ :=
  (matrix_fourth_moment_multivariateGaussian hΛ.posSemidef HasLaw.id B).2

-- The left side is the library's expectation of a random matrix.
example [Nonempty ι] [IsProbabilityMeasure P] (hΛ : Λ.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 Λ) P) (B : Matrix ι ι ℝ) :
    MathlibExt.Probability.MatrixLaplaceTransform.expect P (fun ω => quartic B (X ω)) =
      Λ * (B + Bᵀ) * Λ + (B * Λ).trace • Λ :=
  (matrix_fourth_moment_multivariateGaussian hΛ hX B).2

-- A matrix `B` whose only nonzero entry is `1` gives Isserlis' formula for four coordinates.
example (hΛ : Λ.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 Λ) P) (i j k l : ι) :
    ∫ ω, X ω i * X ω j * X ω k * X ω l ∂P = Λ i j * Λ k l + Λ i k * Λ j l + Λ i l * Λ j k := by
  have h := congrFun₂ (matrix_fourth_moment_multivariateGaussian hΛ hX (single j k 1)).2 i l
  have e (ω : Ω) : quartic (single j k 1) (X ω) i l = X ω i * X ω j * X ω k * X ω l := by
    simp [quartic, Matrix.mul_apply, vecMulVec_apply, single_apply, ite_and, mul_assoc]
  simp only [of_apply, e] at h
  rw [h]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_apply, single_apply, trace, ite_and]
  rw [show Λ k j = Λ j k by simpa using hΛ.isHermitian.apply j k, mul_comm]

-- `B + Bᵀ` is not `2 • B`: here `B 1 0 = 0`, but the entry `(1, 0)` of the expectation is `1`.
example : ∫ x : EuclideanSpace ℝ (Fin 2), quartic (single 0 1 1) x 1 0
    ∂multivariateGaussian 0 1 = 1 := by
  refine (congrFun₂ (matrix_fourth_moment_multivariateGaussian PosSemidef.one HasLaw.id
    (single 0 1 1)).2 1 0).trans ?_
  simp

-- A singular covariance matrix: both coordinates are the same standard normal variable `Z`, so
-- for `B = 1` every entry is `2 * E Z ^ 4 = 6`.
example (i j : Fin 2) : ∫ x, quartic 1 x i j ∂multivariateGaussian 0 !![1, 1; 1, 1] = 6 := by
  have hΛ : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    convert posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  refine (congrFun₂ (matrix_fourth_moment_multivariateGaussian hΛ HasLaw.id 1).2 i j).trans ?_
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Matrix.trace_fin_two]

-- The hypothesis on `Λ` is needed: `multivariateGaussian 0 (-1)` is the point mass at `0`.
example : ∫ x, quartic 1 x 0 0 ∂multivariateGaussian 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ) ≠
    ((-1) * (1 + 1ᵀ) * (-1) + (1 * (-1) : Matrix (Fin 1) (Fin 1) ℝ).trace • (-1) :
      Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have h : ¬ (-1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := fun h => by
    have := h.diag_nonneg (i := 0)
    norm_num at this
  rw [multivariateGaussian_of_not_posSemidef _ h, integral_dirac]
  norm_num [Matrix.mul_apply, vecMulVec_apply, Matrix.trace, Matrix.ofNat_apply]

#print axioms matrix_fourth_moment_multivariateGaussian

end MathlibExtTest.Probability.Distributions.MultivariateGaussianFourthMoment
