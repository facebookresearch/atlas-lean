/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial logarithmic integral

The factor of the radius in planar polar integration makes the logarithmic singularity
integrable. Keeping a positive lower cutoff until the endpoint limit exhibits the
contribution of the primitive at zero.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathlibExt.Analysis.PotentialTheory

/-- **Radial logarithmic integral.** For a real radius `0 < r < 1/2`, the function
`s ↦ s log s` is integrable from zero to `r`. Its primitive
`s² log s / 2 − s² / 4` tends to zero from the right. Letting the lower cutoff decrease
to zero gives the same value as the interval integral, with the following sign convention
and uniform bound.

$$
-\int_0^r s\log s\,ds = -\frac{r^2}{2}\log r + \frac{r^2}{4}
\le r^2 |\log r|.
$$

Source: [J. Kinnunen, *Partial Differential Equations* (§4.5, proof of Theorem 4.19,
Steps 2–3, pp. 111–112, case `n = 2`)][kinnunen2025pde] gives the computation and a
bound with an unspecified constant. The choice of constant one is proved here. -/
public theorem radial_logarithmic_integral {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    IntervalIntegrable (fun s : ℝ => s * Real.log s) volume 0 r ∧
      Tendsto (fun s : ℝ => s ^ 2 * Real.log s / 2 - s ^ 2 / 4) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun a => -(∫ s in a..r, s * Real.log s)) (𝓝[>] 0)
        (𝓝 (-(r ^ 2 / 2) * Real.log r + r ^ 2 / 4)) ∧
      -(∫ s in (0 : ℝ)..r, s * Real.log s) = -(r ^ 2 / 2) * Real.log r + r ^ 2 / 4 ∧
      -(∫ s in (0 : ℝ)..r, s * Real.log s) ≤ r ^ 2 * |Real.log r| := by
  let F (s : ℝ) := s * (s * Real.log s) / 2 - s ^ 2 / 4
  have hF : Continuous F :=
    ((continuous_id'.mul Real.continuous_mul_log).div_const 2).sub
      ((continuous_id'.pow 2).div_const 4)
  have h0 : F 0 = 0 := by simp [F]
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hF.continuousWithinAt
    simpa only [h0] using h
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt F (s * Real.log s) s := by
    have hi := hasDerivAt_id' s
    convert ((hi.fun_mul (Real.hasDerivAt_mul_log hs.ne')).div_const 2).fun_sub
      ((hi.fun_pow 2).div_const 4) using 1
    ring
  have eval (a : ℝ) (ha : 0 ≤ a) (har : a ≤ r) :
      -(∫ s in a..r, s * Real.log s) = -(r ^ 2 / 2) * Real.log r + r ^ 2 / 4 + F a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le har hF.continuousOn
      (fun s hs => hd s (ha.trans_lt hs.1)) (Real.continuous_mul_log.intervalIntegrable a r)]
    dsimp only [F]
    ring
  have heq := eval 0 le_rfl hr.le
  rw [h0, add_zero] at heq
  refine ⟨Real.continuous_mul_log.intervalIntegrable 0 r, ?_, ?_, heq, ?_⟩
  · simpa only [F, sq, mul_assoc] using hlim
  · have h := (tendsto_const_nhds (x := -(r ^ 2 / 2) * Real.log r + r ^ 2 / 4)).add hlim
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with a ha
    exact (eval a ha.1.le ha.2.le).symm
  · have hlog : Real.log r ≤ -(1 / 2) := by
      linarith only [Real.log_le_sub_one_of_pos hr, hr']
    rw [heq, abs_of_nonpos (show Real.log r ≤ 0 by linarith only [hlog])]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg r)]

end MathlibExt.Analysis.PotentialTheory
