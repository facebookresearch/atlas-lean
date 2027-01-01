/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskMeanGrowth
public import MathlibExt.Analysis.Complex.UnivalentDistortion
import MathlibExt.Analysis.Complex.DiskMoments
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.LogOnBall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative moments of normalized univalent functions

Apply the square mean differential estimate to the exponential of a multiple of a
holomorphic logarithm of the derivative. For nonnegative powers
`s` and radii `0 ≤ r < 1`, the circular mean bound has exponent `−16s²` on `1 − r`.
-/

public section

open Set Filter Metric MeasureTheory Real
open scoped Topology
open MathlibExt.Analysis.UnivalentClassSShared

namespace Complex

variable {f : ℂ → ℂ} {s : ℝ}

/-- For normalized univalent `f`, `s ≥ 0`, and `0 ≤ r < 1`, the circular mean of
`‖f'‖ ^ s` about zero at radius `r` is at most `(1 - r) ^ (-(16 * s ^ 2))`. -/
theorem circleAverage_deriv_rpow_le (hf : IsNormalizedUnivalent f) (hs : 0 ≤ s)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (fun z => ‖deriv f z‖ ^ s) 0 r ≤ (1 - r) ^ (-(16 * s ^ 2)) := by
  have hd := hf.1.deriv isOpen_ball
  have hn : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := fun _ hz =>
    deriv_ne_zero_of_injOn isOpen_ball hf.1 hf.2.1 hz
  obtain ⟨g, hg, hg0, he⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    0 1 (deriv f) hd hn 0 (by rw [Complex.exp_zero, hf.2.2.2]) (mem_ball_self zero_lt_one)
  let H (z : ℂ) := cexp (((s / 2 : ℝ) : ℂ) * g z)
  have hH (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt H (H z * (((s / 2 : ℝ) : ℂ) * deriv g z)) z :=
    ((hg.hasDerivAt (isOpen_ball.mem_nhds hz)).const_mul _).cexp
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      4 * ‖deriv H z‖ ^ 2 ≤ 16 * s ^ 2 / (1 - ‖z‖) ^ 2 * ‖H z‖ ^ 2 := by
    have eg : (fun w => cexp (g w)) =ᶠ[𝓝 z] deriv f :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) he
    have he' := eg.deriv_eq
    rw [(hg.hasDerivAt (isOpen_ball.mem_nhds hz)).cexp.deriv, he z hz] at he'
    have hgd : deriv g z = deriv (deriv f) z / deriv f z := by
      rw [← he', mul_div_cancel_left₀ _ (hn z hz)]
    have hle := norm_preSchwarzian_le hf.1 hf.2.1 hz
    rw [(hH z hz).deriv, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ s / 2), hgd]
    calc
      _ ≤ 4 * (‖H z‖ * (s / 2 * (4 / (1 - ‖z‖)))) ^ 2 := by gcongr
      _ = _ := by
        have hpos := sub_pos.mpr (mem_ball_zero_iff.mp hz)
        field_simp
        ring
  have hm := circleAverage_norm_sq_le_of_deriv
    (fun z hz => (hH z hz).differentiableAt.differentiableWithinAt) (by positivity) hb hr hr1
  have h0 : H 0 = 1 := by simp [H, hg0]
  rw [h0, norm_one, one_pow, mul_one] at hm
  refine le_trans (le_of_eq (circleAverage_congr_sphere ?_)) hm
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, show ‖z‖ = r by simpa [mem_sphere, abs_of_nonneg hr] using hz]
    exact hr1
  change ‖deriv f z‖ ^ s = ‖H z‖ ^ 2
  unfold H
  rw [← he z hz', norm_exp, ← Real.exp_mul, norm_exp, ← Real.exp_nat_mul]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Nat.cast_ofNat]
  congr 1
  ring

/-- For normalized univalent `f`, `s ≥ 0`, `q + 16s² < 1`, and `0 ≤ R < 1`, the integral of
`(1 - ‖z‖) ^ (-q) * ‖f' z‖ ^ s` over the closed disk of radius `R` about zero is at most
`2π / (1 - (q + 16s²))`. -/
theorem integral_weighted_deriv_rpow_le (hf : IsNormalizedUnivalent f) (hs : 0 ≤ s)
    {q : ℝ} (hq : q + 16 * s ^ 2 < 1) {R : ℝ} (har : 0 ≤ R) (hR : R < 1) :
    ∫ z in closedBall (0 : ℂ) R, (1 - ‖z‖) ^ (-q) * ‖deriv f z‖ ^ s ≤
      2 * π * (1 / (1 - (q + 16 * s ^ 2))) := by
  let b := q + 16 * s ^ 2
  let P (z : ℂ) := (1 - ‖z‖) ^ (-q) * ‖deriv f z‖ ^ s
  have hc : ContinuousOn P (closedBall 0 R) := by
    have hd := (hf.1.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)
    have hw : ContinuousOn (fun z : ℂ => (1 - ‖z‖) ^ (-q)) (closedBall 0 R) :=
      (continuousOn_const.sub continuous_norm.continuousOn).rpow_const (fun z hz =>
        Or.inl (sub_pos.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR)).ne')
    exact hw.mul (hd.norm.rpow_const (fun _ _ => Or.inr hs))
  have hm : ContinuousOn (circleAverage P 0) (Icc 0 R) := by
    refine Real.ContinuousOn.circleAverage (s := Icc 0 R) ?_ (fun _ h => h.1)
    exact hc.mono (fun z hz => mem_closedBall_zero_iff.mpr (by simpa using hz.2))
  rw [integral_closedBall_eq_circleAverage har hc, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp (r : ℝ) (hr : r ∈ Icc 0 R) : 0 < 1 - r := sub_pos.mpr (hr.2.trans_lt hR)
  have hpow : ContinuousOn (fun r : ℝ => (1 - r) ^ (-b)) (Icc 0 R) :=
    (continuousOn_const.sub continuousOn_id).rpow_const (fun r hr => Or.inl (hp r hr).ne')
  calc
    _ ≤ ∫ r in (0 : ℝ)..R, (1 - r) ^ (-b) := by
      refine intervalIntegral.integral_mono_on har ?_ ?_ ?_
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le har]
        exact continuousOn_id.smul hm
      · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le har])
      intro r hr
      have hr1 := hr.2.trans_lt hR
      have ht : circleAverage P 0 r ≤ (1 - r) ^ (-b) := by
        have he : circleAverage P 0 r = (1 - r) ^ (-q) •
            circleAverage (fun z => ‖deriv f z‖ ^ s) 0 r := by
          rw [← circleAverage_fun_smul]
          refine circleAverage_congr_sphere fun z hz => ?_
          have hn : ‖z‖ = r := by simpa [mem_sphere, abs_of_nonneg hr.1] using hz
          simp [P, hn]
        rw [he, smul_eq_mul, show -b = -q + -(16 * s ^ 2) by unfold b; ring,
          Real.rpow_add (hp r hr)]
        exact mul_le_mul_of_nonneg_left (circleAverage_deriv_rpow_le hf hs hr.1 hr1)
          (Real.rpow_nonneg (hp r hr).le _)
      rw [smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left ht hr.1).trans
        (mul_le_of_le_one_left (Real.rpow_nonneg (hp r hr).le _) hr1.le)
    _ ≤ 1 / (1 - b) := by
      have hb1 : b < 1 := hq
      rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-b)) 1,
        integral_rpow (Or.inl (by linarith : -1 < -b)), show -b + 1 = 1 - b by ring,
        sub_zero, Real.one_rpow]
      exact div_le_div_of_nonneg_right (sub_le_self _
        (Real.rpow_nonneg (sub_pos.mpr hR).le _)) (sub_pos.mpr hb1).le

end Complex
