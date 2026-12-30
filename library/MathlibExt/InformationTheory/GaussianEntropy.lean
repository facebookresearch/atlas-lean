/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-! # Differential entropy of a Gaussian

The differential entropy of `N (0, v)` in nats is `(1/2) log (2 π e v)`,
computed from the density integral using the natural logarithm. This is the
Gaussian case of roadmap package QCI-35 of the Atlas TCS canon roadmap.

Source: Cover and Thomas, Elements of Information Theory (2006),
Section 8.1 (with natural logarithms here rather than base-two logarithms).
-/

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open scoped NNReal
open scoped Real

/-- Differential entropy in nats of the centered Gaussian with variance
`v` (as an integral against Lebesgue measure of its density
times its natural logarithm). The `v ≠ 0` proof parameter is part of the
definition, so the `v = 0` Dirac case, whose differential entropy
is not this finite integral, cannot be formed. -/
noncomputable def gaussEntropy (v : ℝ≥0) (_hv : v ≠ 0) : ℝ :=
  -∫ x : ℝ, gaussianPDFReal 0 v x * Real.log (gaussianPDFReal 0 v x)

private lemma vpos {v : ℝ≥0} (hv : v ≠ 0) : 0 < (v : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)

private lemma log_pdf {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal 0 v x)
      = -(Real.log (2 * Real.pi * (v : ℝ)) / 2) - x ^ 2 / (2 * (v : ℝ)) := by
  have hvR : 0 < (v : ℝ) := vpos hv
  have h2pv : 0 < 2 * Real.pi * (v : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hsqrt_pos : 0 < √(2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr h2pv
  have hsqrt_ne : √(2 * Real.pi * (v : ℝ)) ≠ 0 := ne_of_gt hsqrt_pos
  have hinv_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := inv_ne_zero hsqrt_ne
  have hexp_ne : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≠ 0 := Real.exp_ne_zero _
  have hpdf : gaussianPDFReal 0 v x
      = (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) :=
    congrFun (gaussianPDFReal_def 0 v) x
  rw [hpdf, Real.log_mul hinv_ne hexp_ne, Real.log_inv, Real.log_sqrt h2pv.le,
    Real.log_exp]
  simp only [sub_zero]
  ring

/-- The differential entropy in nats of `N (0, v)` is
`(1 / 2) log (2 π e v)`, with the natural logarithm. -/
theorem gaussEntropy_eq {v : ℝ≥0} (hv : v ≠ 0) :
    gaussEntropy v hv = (1 / 2) * Real.log (2 * π * Real.exp 1 * (v : ℝ)) := by
  unfold gaussEntropy
  have hvR : 0 < (v : ℝ) := vpos hv
  have hvRne : (v : ℝ) ≠ 0 := ne_of_gt hvR
  have h2pv : 0 < 2 * Real.pi * (v : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have h2pv_ne : 2 * Real.pi * (v : ℝ) ≠ 0 := ne_of_gt h2pv
  have hfeq : ∀ x : ℝ, gaussianPDFReal 0 v x * Real.log (gaussianPDFReal 0 v x)
      = (-(Real.log (2 * Real.pi * (v : ℝ)) / 2)) * gaussianPDFReal 0 v x
        - (1 / (2 * (v : ℝ))) * (x ^ 2 * gaussianPDFReal 0 v x) := by
    intro x
    rw [log_pdf hv x]
    ring
  have hmoment : (∫ x, x ^ 2 * gaussianPDFReal 0 v x) = (v : ℝ) := by
    rw [← variance_fun_id_gaussianReal (μ := 0),
      variance_of_integral_eq_zero measurable_id'.aemeasurable integral_id_gaussianReal,
      integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, mul_comm]
  have hint_sq := Integrable.of_integral_ne_zero (hmoment.trans_ne hvRne)
  simp_rw [hfeq]
  rw [integral_sub ((integrable_gaussianPDFReal 0 v).const_mul _) (hint_sq.const_mul _),
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one, integral_const_mul, hmoment]
  have hfrac : (1 / (2 * (v : ℝ))) * (v : ℝ) = 1 / 2 := by
    field_simp
  rw [hfrac]
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ))
      = Real.log (2 * Real.pi * (v : ℝ)) + 1 := by
    have hrewrite : 2 * Real.pi * Real.exp 1 * (v : ℝ)
        = (2 * Real.pi * (v : ℝ)) * Real.exp 1 := by ring
    rw [hrewrite, Real.log_mul h2pv_ne (Real.exp_ne_zero 1), Real.log_exp]
  rw [hlog]
  ring

end InformationTheory
