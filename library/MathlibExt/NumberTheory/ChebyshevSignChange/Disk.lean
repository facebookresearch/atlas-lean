/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.ZeroRemoval
import MathlibExt.Analysis.Complex.LogOnBall
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Variation of the logarithmic derivative on the zero-free disk

Suppose the zeros of `completed` lie on the imaginary axis, `NonnegativeForms weight` holds, and
for all sufficiently large natural `n` the modulus on `‖z‖ = 4n` is at most
`n^(10n) * ‖completed 0‖`. Removing zeros and applying Schwarz’s lemma gives a constant bounding
the real part of the logarithmic derivative from above on `[1,∞)`.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex Metric Filter Set
open scoped Topology

private lemma log_variation {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (ball 0 (2 * T))) (h0 : L 0 = 0)
    (hmax : ∀ z ∈ ball (0 : ℂ) (2 * T), (L z).re ≤ M) {z : ℂ} (hz : ‖z‖ < T / 2) :
    ‖deriv L z - deriv L 0‖ ≤ 16 * M / T ^ 2 * ‖z‖ := by
  have hb (w : ℂ) (hw : ‖w‖ ≤ T) : ‖L w‖ ≤ 2 * M := by
    have hw' : w ∈ ball (0 : ℂ) (2 * T) := by rw [mem_ball, dist_zero_right]; linarith
    refine (borelCaratheodory_zero hM hL hmax (by positivity) hw' h0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd (w : ℂ) (hw : w ∈ ball (0 : ℂ) (T / 2)) : ‖deriv L w‖ ≤ 2 * M / (T / 2) := by
    rw [mem_ball, dist_zero_right] at hw
    have hsub : closedBall w (T / 2) ⊆ ball (0 : ℂ) T :=
      closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
    have hc := hL.mono (closure_ball_subset_closedBall.trans
      (hsub.trans (ball_subset_ball (show T ≤ 2 * T by linarith))))
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < T / 2)
      hc.diffContOnCl (fun y hy => hb y ?_)
    simpa [mem_ball] using (mem_ball.mp (hsub (sphere_subset_closedBall hy))).le
  have hd' := (hL.deriv isOpen_ball).mono
    (ball_subset_ball (show T / 2 ≤ 2 * T by linarith))
  have hm : MapsTo (deriv L) (ball 0 (T / 2)) (closedBall (deriv L 0) (2 * (2 * M / (T / 2)))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le ..).trans ?_
    linarith [hd w hw, hd 0 (mem_ball_self (by positivity))]
  have h := dist_le_div_mul_dist_of_mapsTo_ball hd' hm
    (show z ∈ ball (0 : ℂ) (T / 2) by simpa [mem_ball])
  rw [dist_zero_right, dist_eq_norm] at h
  convert h using 1
  ring

private lemma disk_variation {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hn : ∀ z : ℂ, ‖z‖ < 2 * T → g z ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = 4 * T → ‖g z‖ ≤ Real.exp M * ‖g 0‖)
    {z : ℂ} (hz : ‖z‖ < T / 2) :
    ‖logDeriv g z - logDeriv g 0‖ ≤ 16 * M / T ^ 2 * ‖z‖ := by
  have h0 := hn 0 (by rw [norm_zero]; positivity)
  let f (w : ℂ) := g w * (g 0)⁻¹
  have hf : Differentiable ℂ f := hg.mul_const _
  have hne (w : ℂ) (hw : w ∈ ball (0 : ℂ) (2 * T)) : f w ≠ 0 :=
    mul_ne_zero (hn _ (by simpa [mem_ball] using hw)) (inv_ne_zero h0)
  have ht : 0 < 2 * T := by positivity
  obtain ⟨L, hL, hL0, he⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 0
    (2 * T) f hf.differentiableOn hne 0 (by rw [exp_zero]; exact (mul_inv_cancel₀ h0).symm)
    (mem_ball_self ht)
  have hmax (w : ℂ) (hw : w ∈ ball (0 : ℂ) (2 * T)) : (L w).re ≤ M := by
    rw [← Real.exp_le_exp, ← norm_exp, he w hw]
    apply norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (4 * T)) isBounded_ball
      hf.diffContOnCl _ (subset_closure (ball_subset_ball (by linarith : 2 * T ≤ 4 * T) hw))
    rw [frontier_ball _ (by positivity : 4 * T ≠ 0)]
    intro y hy
    rw [mem_sphere, dist_zero_right] at hy
    rw [show f y = g y / g 0 by rw [div_eq_mul_inv], norm_div,
      div_le_iff₀ (norm_pos_iff.mpr h0)]
    exact hb y hy
  have hder (w : ℂ) (hw : w ∈ ball (0 : ℂ) (2 * T)) : logDeriv g w = deriv L w := by
    have heq : (fun y => exp (L y)) =ᶠ[𝓝 w] f := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using he y hy
    have hd := (hL.hasDerivAt (isOpen_ball.mem_nhds hw)).cexp
    rw [← logDeriv_mul_const w (g 0)⁻¹ (inv_ne_zero h0), logDeriv_apply]
    change deriv f w / f w = _
    rw [← heq.deriv_eq, hd.deriv, ← he w hw, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rw [hder z (by rw [mem_ball, dist_zero_right]; linarith), hder 0 (mem_ball_self ht)]
  exact log_variation hT hM hL hL0 hmax hz

/-- Suppose all zeros of `completed` have real part zero and `NonnegativeForms weight` holds.
Assume also that for all sufficiently large natural `n` and all `z` with `‖z‖ = 4n`,
`‖completed z‖ ≤ n^(10n) * ‖completed 0‖`. There is a real constant `C` such that the real part
of the logarithmic derivative of `completed` at every real `R ≥ 1` is at most `C`. -/
public theorem log_deriv_bound (haxis : ∀ z : ℂ, completed z = 0 → z.re = 0)
    (hw : NonnegativeForms weight)
    (hgrowth : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 4 * n →
      ‖completed z‖ ≤ Real.exp (10 * n * Real.log n) * ‖completed 0‖) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → (logDeriv completed R).re ≤ C := by
  obtain ⟨C, hC⟩ := mass_bound hw
  refine ⟨C + (logDeriv completed 0).re + 1, fun R hR => ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht' := (ht.const_mul (160 * R)).eventually
    (gt_mem_nhds (show 160 * R * 0 < 1 by linarith))
  obtain ⟨n, hn, hsize, hsmall⟩ := (hgrowth.and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2 * R))).and ht')).exists
  have hpos : 1 < (n : ℝ) := by linarith
  have hT : 0 < (n : ℝ) := by linarith
  obtain ⟨g, E, hg, hg0, hne, hb, hd⟩ := remove_zeros haxis hT
  have hRp : 0 < R := by linarith
  have hlog := Real.log_pos hpos
  have he := disk_variation hT (show 0 < 10 * n * Real.log n by positivity) hg hne
    (fun z hz => (hb z hz).trans (by rw [hg0]; exact hn z hz))
    (show ‖(R : ℂ)‖ < n / 2 by rw [Complex.norm_of_nonneg hRp.le]; linarith)
  rw [Complex.norm_of_nonneg hRp.le] at he
  have hdiff := (re_le_norm _).trans he
  rw [sub_re, show 16 * (10 * n * Real.log n) / (n : ℝ) ^ 2 * R =
    160 * R * (Real.log n / (n : ℝ)) by field_simp; ring] at hdiff
  have hzero := hd 0 (by rw [abs_zero]; positivity)
  simp [mass] at hzero
  rw [hd R (by rw [abs_of_pos hRp]; linarith)]
  linarith [hC R hR E]

end MathlibExt.NumberTheory.ChebyshevRace
