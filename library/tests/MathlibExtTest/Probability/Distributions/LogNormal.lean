/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.LogNormal

/-!
# Tests for the log-normal law

The probability instance, no mass on `(-∞, 0]`, the CDF and survival identities at the median
point `t = exp μ`, the degenerate case `v = 0` as a Dirac mass at `exp μ`, and the mean at concrete
parameters, cross-checked against the Dirac mass when `v = 0`. The density: its value at concrete
points, zero off `(0, ∞)` and for `v = 0`, its agreement with the law on a half-line, and its mode
`exp (μ - v)`, which differs from the median `exp μ` by the log-Jacobian shift.
-/

open MeasureTheory ProbabilityTheory Real Set

open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.LogNormal

/-- The log-normal law is a probability measure (found by instance search). -/
example (μ : ℝ) (v : ℝ≥0) : logNormalMeasure μ v univ = 1 := measure_univ

/-- No mass on `(-∞, 0]`. -/
example : logNormalMeasure 1 2 (Iic 0) = 0 := logNormalMeasure_Iic_zero 1 2

/-- The CDF at `t = exp μ` is the Gaussian CDF at its mean. -/
example (μ : ℝ) (v : ℝ≥0) :
    (logNormalMeasure μ v).real (Iic (exp μ)) = (gaussianReal μ v).real (Iic μ) := by
  rw [logNormalMeasure_real_Iic μ v (exp_pos μ), log_exp]

/-- The survival function at `t = exp μ` is the Gaussian survival function at its mean. -/
example (μ : ℝ) (v : ℝ≥0) :
    (logNormalMeasure μ v).real (Ioi (exp μ)) = (gaussianReal μ v).real (Ioi μ) := by
  rw [logNormalMeasure_real_Ioi μ v (exp_pos μ), log_exp]

/-- Zero log-variance: the law is the Dirac mass at `exp μ`. -/
example (μ : ℝ) : logNormalMeasure μ 0 = Measure.dirac (exp μ) :=
  logNormalMeasure_zero_var μ

/-- Mean at `μ = 0`, `v = 2`: `exp 1`. -/
example : ∫ x, x ∂(logNormalMeasure 0 2) = exp 1 := by
  rw [integral_id_logNormalMeasure]
  norm_num

/-- With `v = 0` the mean formula agrees with the Dirac mass at `exp μ`. -/
example (μ : ℝ) : ∫ x, x ∂(logNormalMeasure μ 0) = ∫ x, x ∂(Measure.dirac (exp μ)) := by
  rw [integral_id_logNormalMeasure, integral_dirac]
  simp

/-! ### The density -/

/-- At `x = 1` with `μ = 0`, `v = 1` the density is `1 / √(2 π)`. -/
example : logNormalPDFReal 0 1 1 = 1 / √(2 * π) := by
  rw [logNormalPDFReal_eq 0 1 one_pos]
  simp

/-- The density vanishes on `(-∞, 0]`. -/
example (μ : ℝ) (v : ℝ≥0) : logNormalPDFReal μ v (-1) = 0 :=
  logNormalPDFReal_of_nonpos μ v (by norm_num)

/-- With `v = 0` the density is identically `0`, as the law is a Dirac mass. -/
example (μ x : ℝ) : logNormalPDFReal μ 0 x = 0 := by
  unfold logNormalPDFReal
  split_ifs <;> simp

/-- **Jacobian.** The density at `x = e` is the standard Gaussian density at `log e = 1` divided by
`e`, not the Gaussian density alone. -/
example : logNormalPDFReal 0 1 (exp 1) = gaussianPDFReal 0 1 1 / exp 1 := by
  rw [logNormalPDFReal_of_pos 0 1 (exp_pos 1), log_exp]

/-- The density integrates over `(0, 1]` to the Gaussian mass of `(-∞, 0]`, i.e. `1/2` at
`μ = 0`. -/
example : ∫⁻ x in Ioc 0 1, logNormalPDF 0 1 x = gaussianReal 0 1 (Iic 0) := by
  have h := congrArg (fun m : Measure ℝ => m (Iic 1))
    (logNormalMeasure_eq_withDensity 0 one_ne_zero)
  simp only [withDensity_apply _ measurableSet_Iic] at h
  rw [logNormalMeasure, Measure.map_apply measurable_exp measurableSet_Iic] at h
  have hpre : exp ⁻¹' Iic 1 = Iic 0 := by
    ext y
    simp
  have hz : ∫⁻ x in Iic 1 \ Ioi 0, logNormalPDF 0 1 x = 0 := by
    rw [setLIntegral_congr_fun (measurableSet_Iic.diff measurableSet_Ioi) (g := fun _ => 0)
      (fun x hx => by simp [logNormalPDF, logNormalPDFReal_of_nonpos 0 1 (not_lt.1 hx.2)])]
    simp
  have hsplit : ∫⁻ x in Iic 1, logNormalPDF 0 1 x = ∫⁻ x in Ioc 0 1, logNormalPDF 0 1 x := by
    rw [← lintegral_inter_add_sdiff (μ := volume) (logNormalPDF 0 1) (Iic 1) measurableSet_Ioi,
      hz, add_zero, inter_comm, Ioi_inter_Iic]
  rw [← hsplit, ← h, hpre]

/-- The total mass of the density is `1`. -/
example : ∫⁻ x, logNormalPDF 2 3 x = 1 := lintegral_logNormalPDF_eq_one 2 (by norm_num)

/-- `logNormalPDF` is `ENNReal.ofReal` of the real density. -/
example (μ : ℝ) (v : ℝ≥0) (x : ℝ) : logNormalPDF μ v x = ENNReal.ofReal (logNormalPDFReal μ v x) :=
  rfl

/-- At `v = 0` the density integrates to `0`, not `1`: the hypothesis `v ≠ 0` of
`lintegral_logNormalPDF_eq_one` is needed. -/
example (μ : ℝ) : ∫⁻ x, logNormalPDF μ 0 x = 0 := by
  have : logNormalPDF μ 0 = fun _ => 0 := by
    funext x
    unfold logNormalPDF logNormalPDFReal
    split_ifs <;> simp
  rw [this, lintegral_zero]

/-- A nonpositive point is never the mode: `f(-1) = 0 < f(exp (-1))`. -/
example : ¬ logNormalPDFReal 0 1 (-1) = logNormalPDFReal 0 1 (exp (0 - ((1 : ℝ≥0) : ℝ))) := by
  rw [logNormalPDFReal_eq_mode_iff 0 one_ne_zero]
  intro h
  have := exp_pos (0 - ((1 : ℝ≥0) : ℝ))
  linarith

/-- **Mode, not median.** With `μ = 0` and `v = 1` the density at the median `1` is strictly below
its value at the mode `exp (-1)`. -/
example : logNormalPDFReal 0 1 1 < logNormalPDFReal 0 1 (exp (-1)) := by
  have hmode : exp (0 - ((1 : ℝ≥0) : ℝ)) = exp (-1) := by norm_num
  have hle := logNormalPDFReal_le_mode 0 (v := 1) one_ne_zero 1
  rw [hmode] at hle
  refine lt_of_le_of_ne hle fun h => ?_
  have := (logNormalPDFReal_eq_mode_iff 0 (v := 1) (x := 1) one_ne_zero).1
    (by rw [hmode]; exact h)
  rw [hmode] at this
  have : exp (-1 : ℝ) < 1 := by norm_num
  linarith

/-- The log-density on the original scale carries the log-Jacobian `-log x`. -/
example {x : ℝ} (hx : 0 < x) :
    log (logNormalPDFReal 0 1 x) = -(log x) ^ 2 / 2 - log x - log √(2 * π) := by
  rw [log_logNormalPDFReal 0 one_ne_zero hx]
  norm_num

#print axioms logNormalMeasure_eq_withDensity
#print axioms log_logNormalPDFReal
#print axioms logNormalPDFReal_le_mode
#print axioms logNormalPDFReal_eq_mode_iff
#print axioms lintegral_logNormalPDF_eq_one

end MathlibExtTest.Probability.Distributions.LogNormal
