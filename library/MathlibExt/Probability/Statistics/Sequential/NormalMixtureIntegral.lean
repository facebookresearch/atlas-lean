/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The normal mixture of exponential tilts

For a precision `ρ > 0`, the centred normal law with variance `ρ⁻¹` mixes the exponential tilts
`λ ↦ exp (λ s - λ² v / 2)`. For `v ≥ 0` the mixture has the closed form
`√(ρ / (v + ρ)) · exp (s² / (2 (v + ρ)))`.

## Main result

* `ProbabilityTheory.integral_exp_mul_sub_sq_mul_div_two_gaussianReal`: the closed form.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

/-- **Normal mixture of exponential tilts.** For real numbers $\rho > 0$, $v \ge 0$ and $s$, let
$\lambda$ be a centred normal random variable with variance $1 / \rho$. The mean of
$\exp(\lambda s - \lambda^2 v / 2)$ is

$$\sqrt{\frac{\rho}{v + \rho}} \exp\left(\frac{s^2}{2 (v + \rho)}\right).$$

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
§3.2, Lemma 2 and Eq. (3.6), pp. 1064–1065, and Eq. (3.7), p. 1065 (state the mixture
$m(s, v) = \int \exp(\lambda s - \psi(\lambda) v) \, dF(\lambda)$ of Eq. (3.6), with
$\psi_N(\lambda) = \lambda^2 / 2$ from p. 1060, and the closed form (3.7) of the two-sided normal
mixture boundary); the source does not state this integral. -/
theorem integral_exp_mul_sub_sq_mul_div_two_gaussianReal {ρ : ℝ≥0} (hρ : 0 < ρ) {v : ℝ}
    (hv : 0 ≤ v) (s : ℝ) :
    ∫ l, exp (l * s - l ^ 2 * v / 2) ∂(gaussianReal 0 ρ⁻¹) =
      √(ρ / (v + ρ)) * exp (s ^ 2 / (2 * (v + ρ))) := by
  have hρr : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hc : 0 < v + ρ := by positivity
  set c : ℝ≥0 := v.toNNReal + ρ with hcdef
  have hcr : (c : ℝ) = v + ρ := by rw [hcdef, NNReal.coe_add, Real.coe_toNNReal _ hv]
  have hρ0 : (ρ⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hρ.ne'
  have hc0 : (c⁻¹ : ℝ≥0) ≠ 0 := by
    refine inv_ne_zero ?_
    rw [← NNReal.coe_ne_zero, hcr]
    exact hc.ne'
  have hcoef : (√(2 * π * (ρ : ℝ)⁻¹))⁻¹ = √(ρ / (v + ρ)) * (√(2 * π * (v + ρ)⁻¹))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hpt (l : ℝ) : gaussianPDFReal 0 ρ⁻¹ l * exp (l * s - l ^ 2 * v / 2) =
      √(ρ / (v + ρ)) * (gaussianPDFReal 0 c⁻¹ l * exp (s * l)) := by
    have hexp : exp (-(l - 0) ^ 2 / (2 * (ρ : ℝ)⁻¹)) * exp (l * s - l ^ 2 * v / 2) =
        exp (-(l - 0) ^ 2 / (2 * (v + ρ)⁻¹)) * exp (s * l) := by
      rw [← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    simp only [gaussianPDFReal, NNReal.coe_inv, hcr]
    rw [mul_assoc, hexp, hcoef]
    ring
  have hmgf : ∫ l, exp (s * l) ∂(gaussianReal 0 c⁻¹) = exp (s ^ 2 / (2 * (v + ρ))) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := c⁻¹)) s
    rw [mgf] at h
    rw [h, NNReal.coe_inv, hcr, zero_mul, zero_add, inv_mul_eq_div, div_div,
      mul_comm (v + (ρ : ℝ)) 2]
  calc ∫ l, exp (l * s - l ^ 2 * v / 2) ∂(gaussianReal 0 ρ⁻¹)
      = ∫ l, gaussianPDFReal 0 ρ⁻¹ l * exp (l * s - l ^ 2 * v / 2) := by
        rw [integral_gaussianReal_eq_integral_smul hρ0]
        rfl
    _ = ∫ l, √(ρ / (v + ρ)) * (gaussianPDFReal 0 c⁻¹ l * exp (s * l)) := by
        simp_rw [hpt]
    _ = √(ρ / (v + ρ)) * ∫ l, exp (s * l) ∂(gaussianReal 0 c⁻¹) := by
        rw [integral_const_mul, integral_gaussianReal_eq_integral_smul hc0]
        rfl
    _ = √(ρ / (v + ρ)) * exp (s ^ 2 / (2 * (v + ρ))) := by
        rw [hmgf]

end ProbabilityTheory
