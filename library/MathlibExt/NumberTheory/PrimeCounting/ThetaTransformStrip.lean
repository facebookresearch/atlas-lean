/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LaplaceThetaContinuation
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.NumberTheory.PrimeCounting.ThetaLogLog
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# A strip bound for the Laplace transform of the normalized theta error

Center disks on the line of real part one, where the reciprocal of the pole-removed zeta
function has polynomial growth. The classical zero-free region lets us estimate the logarithmic
derivative on disks of radius proportional to `1 / u`, uniformly up to height `u ^ 12`.
-/

open Filter Set Metric Chebyshev Nat.Primes
open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted

namespace MetaMathlibExt.ThetaEstimate

private lemma disc {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c s : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hs : ‖s - c‖ ≤ r / 4)
    (hn : ∀ z ∈ ball c r, g z ≠ 0) (hb : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp M * ‖g c‖) :
    ‖deriv g s / g s‖ ≤ 2 * M / (r / 4) := by
  have hd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) :=
    (hg.differentiableOn.deriv isOpen_ball).div hg.differentiableOn hn
  obtain ⟨L, h0, hL⟩ := hd.isExactOn_ball.with_val_at c 0
  have hdiff : DifferentiableOn ℂ L (ball c r) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  have he : ∀ z ∈ ball c r, HasDerivAt (fun w => g w * Complex.exp (-L w)) 0 z := by
    intro z hz
    convert (hg z).hasDerivAt.mul (hL z hz).neg.cexp using 1
    have := hn z hz
    field_simp
    ring
  have hre (z : ℂ) (hz : z ∈ ball c r) : (L z).re ≤ M := by
    have hc := mem_ball_self (x := c) hr
    have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw => (he w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (he w hw).deriv) hz hc
    simp only [h0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv] at h
    have h' := congrArg norm ((div_eq_iff (Complex.exp_ne_zero _)).mp h)
    rw [norm_mul, Complex.norm_exp] at h'
    apply Real.exp_le_exp.mp
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hn c hc))
    rw [← h', mul_comm ‖g c‖]
    exact hb z hz
  have hsub (z : ℂ) (hz : z ∈ closedBall s (r / 4)) : ‖z - c‖ ≤ r / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_sub_le_norm_sub_add_norm_sub z s c]
  have hsc : closedBall s (r / 4) ⊆ ball c r := fun z hz => by
    rw [mem_ball, dist_eq_norm]; linarith [hsub z hz]
  rw [← (hL s (hsc (mem_closedBall_self (by positivity)))).deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity : r / 4 ≠ 0)]
    exact hdiff.mono hsc
  intro z hz
  have hz' := hsub z (sphere_subset_closedBall hz)
  have hmap : MapsTo (fun w : ℂ => c + w) (ball 0 r) (ball c r) := by
    intro w hw; simpa [mem_ball, dist_eq_norm] using hw
  have h := Complex.borelCaratheodory_zero hM
    (hdiff.comp ((differentiable_const c).add differentiable_id).differentiableOn hmap)
    (fun w hw => hre _ (hmap hw)) hr
    (show z - c ∈ ball (0 : ℂ) r by rw [mem_ball, dist_zero_right]; linarith) (by simp [h0])
  simp only [Function.comp_apply, Pi.add_apply, id, add_sub_cancel] at h
  exact h.trans ((div_le_iff₀ (by linarith : 0 < r - ‖z - c‖)).mpr (by gcongr; linarith))

private lemma disk_parameters {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    ∀ᶠ u : ℝ in atTop, 256 / u * Real.log (u ^ 13) < b ∧
      (u ^ 13) ^ 3 * (u ^ 13) ^ a ≤ Real.exp u := by
  have small (C : ℝ) (hC : 0 < C) : ∀ᶠ u : ℝ in atTop, C * Real.log u ≤ u := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (inv_pos.mpr hC),
      eventually_ge_atTop 1] with u hu hu'
    rw [Real.norm_of_nonneg (Real.log_nonneg hu'), id, Real.norm_of_nonneg (by linarith),
      ← div_eq_inv_mul, le_div_iff₀ hC, mul_comm] at hu
    exact hu
  filter_upwards [eventually_ge_atTop 2, small (2 * 256 * 13 / b) (by positivity),
    small (13 * (3 + a)) (by positivity)] with u hu h1 h2
  have hp : 0 < u := by linarith
  constructor
  · rw [Real.log_pow, Nat.cast_ofNat, div_mul_eq_mul_div, div_lt_iff₀ hp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h1
    linarith [mul_pos hb hp]
  · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow (by positivity), Real.log_pow]
    push_cast
    linarith

/-- For all sufficiently large real `u` and every complex `z` satisfying `|Re z| ≤ 57/u`
and `|Im z| ≤ u¹² + 57/u`, the continuation of the Laplace transform of the normalized
theta error is analytic at `z` and has norm at most `u²` there. -/
public theorem transform_strip : ∀ᶠ u : ℝ in atTop, ∀ z : ℂ,
    |z.re| ≤ 57 * (1 / u) → |z.im| ≤ u ^ 12 + 57 * (1 / u) →
    AnalyticAt ℂ normalizedThetaErrorContinuation z ∧
      ‖normalizedThetaErrorContinuation z‖ ≤ u ^ 2 := by
  obtain ⟨a, ha, hcenter⟩ := line_bound
  obtain ⟨b, hb, hzero⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  obtain ⟨D, hD⟩ := logDirichletCorrection_bounded (σ := 3 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop 1024, eventually_ge_atTop D, disk_parameters ha hb,
    (tendsto_pow_atTop (by decide : 13 ≠ 0)).eventually hcenter] with u hu hdu hpar hline z hr hi
  have hp : 0 < u := by linarith
  have hd : 256 / u ≤ 1 / 4 := by rw [div_le_iff₀ hp]; linarith
  have hbig : u ^ 12 + 4 ≤ u ^ 13 := by
    have h12 := le_self_pow₀ (by linarith : 1 ≤ u) (by decide : 12 ≠ 0)
    rw [pow_succ]; nlinarith
  have hX : 20 ≤ u ^ 13 := by
    exact le_trans (by linarith : 20 ≤ u) (le_self_pow₀ (by linarith) (by decide))
  have hscale : 256 / u = 256 * (1 / u) := by ring
  let c : ℂ := 1 + z.im * Complex.I
  have hc : c.re = 1 := by simp [c]
  have hci : c.im = z.im := by simp [c]
  have hc' := hline c hc (by rw [hci]; linarith)
  have region (w : ℂ) (hw : w ∈ ball c (256 / u)) :
      1 - 256 / u < w.re ∧ 2 + |w.im| ≤ u ^ 13 ∧ ‖w - 1‖ ≤ u ^ 13 := by
    rw [mem_ball, dist_eq_norm] at hw
    have hre := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hw)
    rw [Complex.sub_re, hc] at hre
    have him := (Complex.abs_im_le_norm _).trans_lt hw
    rw [Complex.sub_im, hci] at him
    have hm : 2 + |w.im| ≤ u ^ 13 := by linarith [abs_sub_abs_le_abs_sub w.im z.im]
    refine ⟨by linarith, hm, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.sub_re, Complex.one_re]
    rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith
  have hn (w : ℂ) (hw : w ∈ ball c (256 / u)) : riemannZeta₁ w ≠ 0 := by
    by_cases he : w = 1
    · simp [he]
    have hw' := region w hw
    have hlog := Real.log_pos (by linarith [abs_nonneg w.im] : 1 < 2 + |w.im|)
    have hl : 256 / u < b / Real.log (2 + |w.im|) := by
      rw [lt_div_iff₀ hlog]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) hw'.2.1) (by positivity)) hpar.1
    have h := hzero w he (by linarith [hw'.1])
    rw [riemannZeta_eq_inv_sub_mul he] at h
    exact right_ne_zero_of_mul h
  have hg (w : ℂ) (hw : w ∈ ball c (256 / u)) :
      ‖riemannZeta₁ w‖ ≤ Real.exp u * ‖riemannZeta₁ c‖ := by
    have hw' := region w hw
    rw [← div_le_iff₀ (norm_pos_iff.mpr (riemannZeta₁_ne_zero_of_one_le_re hc.ge)),
      div_eq_mul_inv, ← norm_inv]
    have hwz : ‖riemannZeta₁ w‖ ≤ (u ^ 13) ^ 3 := by
      refine (zeta₁_bound (R := u ^ 13) (by linarith) (z := w) (by linarith [hw'.1])
        (by linarith [hw'.2.2])).trans ?_
      rw [pow_succ (u ^ 13) 2, mul_comm ((u ^ 13) ^ 2)]
      exact mul_le_mul_of_nonneg_right hX (sq_nonneg _)
    exact (mul_le_mul hwz hc' (by positivity) (by positivity)).trans hpar.2
  have hs : ‖z + 1 - c‖ ≤ 256 / u / 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, hc, Complex.sub_im,
      Complex.add_im, Complex.one_im, hci, add_sub_cancel_right, add_zero, sub_self, abs_zero]
    linarith [show 0 < 1 / u by positivity]
  have hne := hn (z + 1) (by rw [mem_ball, dist_eq_norm]; linarith [show 0 < 256 / u by positivity])
  have hq := disc differentiable_riemannZeta₁ (by positivity) hp hs hn hg
  rw [show 2 * u / (256 / u / 4) = u ^ 2 / 32 by field_simp; ring] at hq
  have hz : 3 / 4 ≤ (z + 1).re := by simp; linarith [(abs_le.mp hr).1]
  have hl := hz.trans (Complex.re_le_norm _)
  have hp' : 0 < ‖z + 1‖ := by linarith
  unfold normalizedThetaErrorContinuation shiftedLogDirichletContinuation logDirichletContinuation
  constructor
  · have ha : AnalyticAt ℂ riemannZeta₁ (z + 1) :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ _ (mem_univ _)
    have hc := logDirichletCorrection_analyticOn (z + 1) (show 1 / 2 < (z + 1).re by linarith)
    have ht : AnalyticAt ℂ (fun w : ℂ => w + 1) z := analyticAt_id.add analyticAt_const
    exact ((((ha.deriv.div ha hne).neg.sub hc).comp (f := fun w : ℂ => w + 1) ht).sub
      analyticAt_const).div ht (norm_pos_iff.mp hp')
  · rw [norm_div, div_le_iff₀ hp']
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_neg, norm_one]
    nlinarith [hD _ hz, mul_le_mul_of_nonneg_left hl (sq_nonneg u)]

end MetaMathlibExt.ThetaEstimate
