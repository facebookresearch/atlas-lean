/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.GilPelaez
import Mathlib.Probability.Distributions.Cauchy

/-! # Tests for `MathlibExt.Analysis.GilPelaez`

Gil-Pelaez on a point mass `δ_a`, with the three limits computed from the measure: `1` left of the
atom, `0` right of it, and the mid-p value `½` at the atom (so the formula does not return
`μ(x, ∞)` at an atom). Helpers checked on the same law and at `t = 0`. -/

open MeasureTheory MathlibExt.Analysis.GilPelaez Set Filter Topology

namespace MathlibExtTest.GilPelaez

/-- The Gil-Pelaez partial integral `½ + π⁻¹ ∫₀^T Im(e^{-i t x} φ_μ(t)) / t dt`. -/
noncomputable abbrev gp (μ : Measure ℝ) (x T : ℝ) : ℝ :=
  1 / 2 + Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, (Complex.exp (-(t * x) * Complex.I) * charFun μ t).im / t

/-- At the atom: the limit is the mid-p value `½`, not `δ₀(0, ∞) = 0`. -/
example : Tendsto (gp (Measure.dirac (0 : ℝ)) 0) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_gilPelaez (μ := Measure.dirac (0 : ℝ)) (integrable_dirac (by simp)) 0
  have hv : ((Measure.dirac (0 : ℝ)).real (Ioi 0) + (Measure.dirac (0 : ℝ)).real (Ici 0)) / 2 =
      1 / 2 := by
    simp
  rw [hv] at h
  exact h

/-- Left of the atom (`x < a`) the limit is `1`. -/
example {a x : ℝ} (hx : x < a) : Tendsto (gp (Measure.dirac a) x) atTop (𝓝 1) := by
  have h := tendsto_gilPelaez (μ := Measure.dirac a) (integrable_dirac (by simp)) x
  have hv : ((Measure.dirac a).real (Ioi x) + (Measure.dirac a).real (Ici x)) / 2 = 1 := by
    simp [hx, hx.le]
  rw [hv] at h
  exact h

/-- Right of the atom (`a < x`) the limit is `0`. -/
example {a x : ℝ} (hx : a < x) : Tendsto (gp (Measure.dirac a) x) atTop (𝓝 0) := by
  have h := tendsto_gilPelaez (μ := Measure.dirac a) (integrable_dirac (by simp)) x
  have hv : ((Measure.dirac a).real (Ioi x) + (Measure.dirac a).real (Ici x)) / 2 = 0 := by
    simp [not_lt.2 hx.le, hx]
  rw [hv] at h
  exact h

/-- `∫ sign(y - x) dδ₀(y) = sign(-x)` at `x = 0`: `0 + 1 - 1 = 0`. -/
example : ∫ y, Real.sign (y - 0) ∂(Measure.dirac (0 : ℝ)) = 0 := by
  rw [integral_sign_sub]
  simp

/-- At `t = 0` the imaginary part vanishes on both sides. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    (Complex.exp (-(0 * x) * Complex.I) * charFun μ 0).im = ∫ y, Real.sin (0 * (y - x)) ∂μ :=
  im_cexp_mul_charFun μ 0 x

example (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∫ y, Real.sin (0 * (y - x)) ∂μ = 0 := by simp

section IntervalInversion

open Complex ProbabilityTheory

private noncomputable def integrand (μ : Measure ℝ) (a b t : ℝ) : ℂ :=
  if t = 0 then ↑(b - a) else
    (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (I * t) * charFun μ t

private noncomputable def truncated (μ : Measure ℝ) (a b T : ℝ) : ℂ :=
  (∫ t in -T..T, integrand μ a b t) / (2 * Real.pi)

-- The singular quotient itself tends to b-a, regardless of the first moment of the law.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) :
    Tendsto (fun t : ℝ ↦ (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (I * t) * charFun μ t)
      (𝓝[≠] 0) (𝓝 (↑(b - a) : ℂ)) := by
  have h : ContinuousAt (integrand μ a b) 0 := (charFun_interval_inversion μ hab).1
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [integrand, ite_true] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := 0)] with t ht
  exact ite_eq_right ht

-- The uniform bound follows the interval length, not the truncation parameter.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : ‖integrand μ (-2) 3 t‖ ≤ 5 := by
  have h := (charFun_interval_inversion μ (a := -2) (b := 3) (by norm_num)).2.1 t
  change ‖integrand μ (-2) 3 t‖ ≤ 3 - (-2 : ℝ) at h
  norm_num at h
  exact h

-- Interior mass counts fully, whereas atoms at either end count only half.
example : Tendsto (truncated (Measure.dirac (0 : ℝ)) (-1) 1) atTop (𝓝 1) := by
  have h := (charFun_interval_inversion (Measure.dirac (0 : ℝ)) (a := -1) (b := 1)
    (by norm_num)).2.2
  change Tendsto (truncated _ _ _) _ _ at h
  norm_num [measureReal_def, Measure.dirac_apply', Set.indicator_apply] at h
  exact h

example {a b : ℝ} (hab : a < b) (z : ℝ) (hz : z = a ∨ z = b) :
    Tendsto (truncated (Measure.dirac z) a b) atTop (𝓝 (1 / 2)) := by
  have h := (charFun_interval_inversion (Measure.dirac z) hab).2.2
  change Tendsto (truncated _ _ _) _ _ at h
  rcases hz with rfl | rfl <;> simpa [measureReal_def, Measure.dirac_apply', Set.indicator_apply]
    using h

-- The Cauchy law needs no finite-mean hypothesis. Its endpoint correction is zero.
example {a b : ℝ} (hab : a < b) : Tendsto (truncated (cauchyMeasure 0 1) a b) atTop
    (𝓝 (↑((cauchyMeasure 0 1).real (Ioo a b)) : ℂ)) := by
  have h := (charFun_interval_inversion (cauchyMeasure 0 1) hab).2.2
  change Tendsto (truncated _ _ _) _ _ at h
  have hz : (cauchyMeasure 0 1).real ({a, b} : Set ℝ) = 0 := by
    rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero, measureReal_def]
    rw [(Set.toFinite ({a, b} : Set ℝ)).measure_zero, ENNReal.toReal_zero]
  simpa only [hz, zero_div, add_zero] using h

end IntervalInversion

end MathlibExtTest.GilPelaez
