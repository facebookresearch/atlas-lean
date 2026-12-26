/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Gaussian integral of a positive definite quadratic form

For a positive definite real symmetric `g × g` matrix `y`,
`∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}`.

The proof diagonalizes `y` by an orthogonal matrix, which preserves Lebesgue measure on `ℝ^g`,
and multiplies the one-dimensional Gaussian integrals `∫_ℝ exp(-2π λ t²) dt = (2λ)^{-1/2}` over
the eigenvalues `λ` of `y`.

## Main results

* `Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec`:
  `∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}` for positive definite `y`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Real

namespace Matrix.PosDef

variable {g : ℕ}

/-- **The Gaussian integral of a positive definite form**: for a positive definite real symmetric
`g × g` matrix `y`, `∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}`. -/
theorem integral_exp_neg_two_pi_dotProduct_mulVec
    {y : Matrix (Fin g) (Fin g) ℝ} (hy : y.PosDef) :
    ∫ p : Fin g → ℝ, Real.exp (-2 * π * (p ⬝ᵥ y *ᵥ p)) =
      (((2 : ℝ) • y).det ^ (1 / 2 : ℝ))⁻¹ := by
  classical
  have hA := hy.isHermitian
  set U : Matrix (Fin g) (Fin g) ℝ := (hA.eigenvectorUnitary : Matrix (Fin g) (Fin g) ℝ)
    with hU
  set ev := hA.eigenvalues with hev
  have hUU : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    simpa [hU, Matrix.star_eq_conjTranspose] using this
  have hspec : y = U * diagonal ev * Uᵀ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [RCLike.ofReal_real_eq_id, Matrix.star_eq_conjTranspose] using this
  have hquad : ∀ p, p ⬝ᵥ y *ᵥ p = ∑ i, ev i * (Uᵀ *ᵥ p) i ^ 2 := by
    intro p
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdetU : |(Uᵀ).det| = 1 := by
    have h := congrArg det hUU
    rw [det_mul, det_one, det_transpose] at h
    rw [det_transpose]
    rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> simp [h1]
  have hmap : Measure.map (toLin' Uᵀ) (volume : Measure (Fin g → ℝ)) = volume := by
    rw [Matrix.toLin'_apply', Real.map_matrix_volume_pi_eq_smul_volume_pi (by
      intro h0; rw [h0, abs_zero] at hdetU; exact zero_ne_one hdetU)]
    rw [abs_inv, hdetU, inv_one, ENNReal.ofReal_one, one_smul]
  set h : (Fin g → ℝ) → ℝ := fun x ↦ Real.exp (-2 * π * ∑ i, ev i * x i ^ 2) with hh
  have hcont : Continuous h := by
    rw [hh]; fun_prop
  calc ∫ p : Fin g → ℝ, Real.exp (-2 * π * (p ⬝ᵥ y *ᵥ p))
        = ∫ p : Fin g → ℝ, h (toLin' Uᵀ p) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          simp only [hh, hquad, toLin'_apply]
    _ = ∫ x, h x ∂(Measure.map (toLin' Uᵀ) volume) :=
          (integral_map (toLin' Uᵀ).continuous_of_finiteDimensional.measurable.aemeasurable
            hcont.aestronglyMeasurable).symm
    _ = ∫ x : Fin g → ℝ, ∏ i, Real.exp (-(2 * π * ev i) * x i ^ 2) := by
          rw [hmap]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [hh, Finset.mul_sum, ← Real.exp_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∏ i, ∫ t : ℝ, Real.exp (-(2 * π * ev i) * t ^ 2) := by
          rw [volume_pi]
          exact integral_fintype_prod_eq_prod (fun i t ↦ Real.exp (-(2 * π * ev i) * t ^ 2))
    _ = ∏ i, ((2 * ev i) ^ (1 / 2 : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hpos : 0 < ev i := hy.eigenvalues_pos i
          rw [integral_gaussian, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
          congr 1
          field_simp
    _ = (((2 : ℝ) • y).det ^ (1 / 2 : ℝ))⁻¹ := by
          rw [Finset.prod_inv_distrib, Real.finsetProd_rpow _ _
            (fun i _ ↦ by have := hy.eigenvalues_pos i; positivity)]
          congr 2
          rw [det_smul, hA.det_eq_prod_eigenvalues, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          simp [hev]

end Matrix.PosDef
