/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.GaussianScoreDenoiser

/-! # Tests for the score and optimal denoiser for Gaussian data

On `ℝ² × ℝ²` with independent coordinates `X₀ ~ N(0, Σ)` for the singular covariance
`Σ = diag(1, 0)` and `ε ~ N(0, I)`, observed as `X = X₀ + ε` (`σ = 1`): `C = diag(2, 1)`, the
score of the density of `X` is `x ↦ (-x₀ / 2, -x₁)`, and the optimal denoiser is
`E[X₀ | X] = (X₀ + ε) ⊙ (1/2, 0)`: it halves the first coordinate of the observation and returns
the mean `0` in the second, where the data has no variance. The spectral form applies to every
positive semidefinite covariance with Mathlib's basis of eigenvectors.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open Cslib.MachineLearning.GaussianScoreDenoiser Cslib.MachineLearning.ScoreDiffusion

namespace CSLibExtTest.MachineLearning.GaussianScoreDenoiser

-- The singular data covariance `diag(1, 0)`.
private noncomputable abbrev S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]

private theorem posSemidef_S : S.PosSemidef :=
  PosSemidef.diagonal fun i => by fin_cases i <;> simp

-- Independent `X₀ ~ N(0, diag(1, 0))` and `ε ~ N(0, I)`.
private noncomputable abbrev P :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian 0 S).prod (multivariateGaussian 0 1)

private theorem indep : IndepFun (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    ω.1) (fun ω => ω.2) P :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private theorem law_fst :
    P.map (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ω.1) =
      multivariateGaussian 0 S := by
  rw [show (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ω.1) = Prod.fst
    from rfl, Measure.map_fst_prod, measure_univ, one_smul]

private theorem law_snd :
    P.map (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ω.2) =
      multivariateGaussian 0 1 := by
  rw [show (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ω.2) = Prod.snd
    from rfl, Measure.map_snd_prod, measure_univ, one_smul]

-- `C = Σ + 1² I = diag(2, 1)`, so `C⁻¹ = diag(1/2, 1)`.
private theorem inv_C : (S + (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
    diagonal ![1 / 2, 1] := by
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_two]

private theorem toEuclideanLin_diagonal (d : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    toEuclideanLin (diagonal d) v = toLp 2 fun i => d i * v i := by
  apply WithLp.ofLp_injective
  funext i
  simp [mulVec_diagonal]

/-- The score of `N(0, diag(2, 1))`, the law of `X`, is `x ↦ (-x₀ / 2, -x₁)`. -/
example : logDensityScore (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
      (S + (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
    fun x => toLp 2 ![-(x 0 / 2), -x 1] := by
  obtain ⟨-, -, ⟨-, -, -, -, hscore⟩, -, -⟩ :=
    score_and_optimal_denoiser posSemidef_S measurable_fst measurable_snd indep law_fst law_snd
      one_pos
  rw [hscore]
  funext x
  rw [inv_C, toEuclideanLin_diagonal]
  ext i
  fin_cases i <;> simp [inv_mul_eq_div]

/-- The optimal denoiser for the singular covariance `diag(1, 0)` and `σ = 1`: given
`X = X₀ + ε`, `E[X₀ | X] = (X₀ + ε) ⊙ (1/2, 0)` almost surely. -/
example : P[fun ω => ω.1 | MeasurableSpace.comap
      (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ω.1 + (1 : ℝ) • ω.2)
      inferInstance] =ᵐ[P] fun ω => toLp 2 ![(ω.1 0 + ω.2 0) / 2, 0] := by
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, hcem, -, -, -⟩, -⟩ :=
    score_and_optimal_denoiser posSemidef_S measurable_fst measurable_snd indep law_fst law_snd
      one_pos
  filter_upwards [hcem] with ω hω
  rw [hω, inv_C, diagonal_mul_diagonal, toEuclideanLin_diagonal]
  ext i
  fin_cases i <;> simp [inv_mul_eq_div]

/-- The basis of eigenvectors that Mathlib's spectral theorem provides satisfies the hypotheses of
the spectral form, for every positive semidefinite covariance. -/
example {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {X₀ ε : Ω → EuclideanSpace ℝ ι} (hX₀ : Measurable X₀) (hε : Measurable ε)
    (hind : IndepFun X₀ ε P) (hX₀l : P.map X₀ = multivariateGaussian μ S)
    (hεl : P.map ε = multivariateGaussian 0 1) {σ : ℝ} (hσ : 0 < σ) :
    (S + σ ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = ∑ k, (hS.isHermitian.eigenvalues k + σ ^ 2)⁻¹ •
      vecMulVec (ofLp (hS.isHermitian.eigenvectorBasis k))
        (ofLp (hS.isHermitian.eigenvectorBasis k)) :=
  (score_and_optimal_denoiser_spectral hS hX₀ hε hind hX₀l hεl hσ
    hS.isHermitian.eigenvectorBasis hS.isHermitian.eigenvalues fun k => by
      apply WithLp.ofLp_injective
      simpa using hS.isHermitian.mulVec_eigenvectorBasis k).2.1

end CSLibExtTest.MachineLearning.GaussianScoreDenoiser
