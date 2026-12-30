/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.Magnitude
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A simple singleton fiber of the sewn power -/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BankLaine

open _root_.Complex Set Metric Topology ConformalWelding
open Filter hiding join

private def quotient (W : Pair) (z : ℂ) := join W z / shift z ^ β
private def defect (W : Pair) (z : ℂ) := log (quotient W z) / β
private def errorTerm (W : Pair) (z : ℂ) := shift z * (exp (defect W z) - 1)

private lemma beta_ne : β ≠ 0 := by
  intro h
  have := beta_bounds.1
  rw [h, zero_re] at this
  norm_num at this

private def Accurate (W : Pair) (z : ℂ) := quotient W z ∈ slitPlane ∧
  ‖defect W z‖ < 1 / 2 ∧ ‖errorTerm W z‖ ≤ ‖shift z‖ / 100

variable {W : Pair}

private lemma accurate_eventually (hw : Sewn W) : ∃ R : ℝ, 1 ≤ R ∧
    ∀ z, R ≤ ‖z‖ → Accurate W z := by
  have hc : ContinuousAt (fun w : ℂ => log w / β) 1 :=
    (continuousAt_clog one_mem_slitPlane).div_const _
  have he : ContinuousAt (fun w : ℂ => exp (log w / β) - 1) 1 := hc.cexp.sub_const _
  have hg : ∀ᶠ w : ℂ in 𝓝 1, w ∈ slitPlane ∧ ‖log w / β‖ < 1 / 2 ∧
      ‖exp (log w / β) - 1‖ < 1 / 100 := by
    refine (isOpen_slitPlane.eventually_mem one_mem_slitPlane).and ?_
    exact (hc.norm.eventually (eventually_lt_nhds (by norm_num))).and
      (he.norm.eventually (eventually_lt_nhds (by norm_num)))
  obtain ⟨δ, hd, hh⟩ := Metric.mem_nhds_iff.mp hg
  obtain ⟨R, hr⟩ := hw.relative (half_pos hd)
  refine ⟨max 1 R, le_max_left _ _, fun z hz => ?_⟩
  have hn : shift z ^ β ≠ 0 := cpow_ne_zero_iff_of_exponent_ne_zero beta_ne |>.mpr (shift_ne z)
  have hm : quotient W z ∈ ball (1 : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, quotient, div_sub_one hn, norm_div]
    exact lt_of_le_of_lt ((div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
      (hr z ((max_le_iff.mp hz).2))) (half_lt_self hd)
  obtain ⟨h₁, h₂, h₃⟩ := hh hm
  refine ⟨h₁, h₂, ?_⟩
  rw [errorTerm, norm_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h₃.le (norm_nonneg _)

private lemma representation {z : ℂ} (h : Accurate W z) :
    exp ((log (shift z) + defect W z) * β) = join W z := by
  have hn := (cpow_ne_zero_iff_of_exponent_ne_zero beta_ne).mpr (shift_ne z)
  rw [add_mul, exp_add, ← cpow_def_of_ne_zero (shift_ne z), defect, div_mul_cancel₀ _ beta_ne,
    exp_log (slitPlane_ne_zero h.1), quotient, mul_div_cancel₀ _ hn]

private lemma unwrap {z w : ℂ} (hz : Accurate W z) (hw : Accurate W w)
    (he : join W z = join W w) (ha : |(shift z).arg - (shift w).arg| ≤ 3 * Real.pi / 2) :
    shift z + errorTerm W z = shift w + errorTerm W w := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp
    ((representation hz).trans (he.trans (representation hw).symm))
  have ht : log (shift z) + defect W z = log (shift w) + defect W w +
      (k : ℂ) * (2 * Real.pi * I - Real.log 3) := by
    apply mul_right_cancel₀ beta_ne
    rw [add_mul (log (shift w) + _), mul_assoc (k : ℂ), period]
    exact hk
  have hi := congrArg im ht
  simp only [add_im, log_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero,
    sub_im, ofReal_im, sub_zero, mul_re, ofReal_re] at hi
  norm_num at hi
  have hx := abs_lt.mp ((abs_im_le_norm _).trans_lt hz.2.1)
  have hy := abs_lt.mp ((abs_im_le_norm _).trans_lt hw.2.1)
  have h₀ : k = 0 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp ha
    rcases lt_trichotomy k 0 with h | h | h
    · have hh : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_gt_three]
    · exact h
    · have hh : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [Real.pi_gt_three]
  rw [h₀, Int.cast_zero, zero_mul, add_zero] at ht
  have h := congrArg exp ht
  rw [exp_add, exp_add, exp_log (shift_ne _), exp_log (shift_ne _)] at h
  unfold errorTerm
  linear_combination h

private lemma error_diff (hw : Sewn W) {z : ℂ} (hz : 0 < z.im) (h : Accurate W z) :
    DifferentiableAt ℂ (errorTerm W) z := by
  have hn : {u : ℂ | 0 < u.im} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds hz
  have hj : DifferentiableAt ℂ (join W) z :=
    (hw.1.above.differentiableAt hn).congr_of_eventuallyEq
      (eventuallyEq_of_mem hn fun _ ht => ite_eq_left ht)
  have hs : DifferentiableAt ℂ shift z :=
    (differentiableAt_id.add_const I).congr_of_eventuallyEq
      (eventuallyEq_of_mem hn fun _ ht => ite_eq_left ht)
  have hsl : shift z ∈ slitPlane := by
    rw [shift, ite_eq_left hz]
    exact mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have hq : DifferentiableAt ℂ (quotient W) z :=
    hj.div (hs.cpow_const hsl) ((cpow_ne_zero_iff_of_exponent_ne_zero beta_ne).mpr (shift_ne z))
  exact hs.mul (((hq.clog h.1).div_const β).cexp.sub_const _)

private lemma close_injective (hw : Sewn W) {R t : ℝ} (hr : ∀ z, R ≤ ‖z‖ → Accurate W z)
    (ht : 64 ≤ t) (ht' : 2 * R ≤ t) : InjOn (join W) (ball (t * I) (t / 4)) := by
  let c := (t : ℂ) * I
  have ht₀ : 0 < t := by linarith
  have hn : ‖c‖ = t := by
    unfold c
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht₀, norm_I, mul_one]
  have hin (z : ℂ) (hz : dist z c ≤ t / 2) :
      0 < z.im ∧ Accurate W z ∧ ‖shift z‖ ≤ 2 * t := by
    rw [dist_eq_norm] at hz
    have h₁ := (abs_le.mp ((abs_im_le_norm _).trans hz)).1
    rw [sub_im, show c.im = t by simp [c]] at h₁
    have h₂ := norm_le_norm_sub_add c z
    rw [norm_sub_rev, hn] at h₂
    exact ⟨by linarith, hr _ (by linarith), (shift_bounds z).2.2.trans
      (by linarith [norm_le_norm_sub_add z c])⟩
  have hb (z : ℂ) (hz : z ∈ ball c (t / 4)) : dist z c ≤ t / 2 := by
    linarith [mem_ball.mp hz]
  have hd (z : ℂ) (hz : z ∈ ball c (t / 4)) : DifferentiableAt ℂ (errorTerm W) z :=
    error_diff hw (hin z (hb z hz)).1 (hin z (hb z hz)).2.1
  have he (z : ℂ) (hz : z ∈ ball c (t / 4)) : ‖deriv (errorTerm W) z‖ ≤ 1 / 2 := by
    have hm (u : ℂ) (hu : u ∈ closedBall z (t / 4)) : dist u c ≤ t / 2 := by
      linarith [dist_triangle u z c, mem_closedBall.mp hu, mem_ball.mp hz]
    have hdiff : DifferentiableOn ℂ (errorTerm W) (closedBall z (t / 4)) := fun u hu =>
      (error_diff hw (hin u (hm u hu)).1 (hin u (hm u hu)).2.1).differentiableWithinAt
    have hd' := hdiff.mono (closure_minimal ball_subset_closedBall isClosed_closedBall)
    apply (norm_deriv_le_of_forall_mem_sphere_norm_le (C := t / 50) (by positivity)
      hd'.diffContOnCl ?_).trans
    · rw [div_le_iff₀ (by positivity)]; linarith
    · intro u hu
      obtain ⟨-, h₁, h₂⟩ := hin u (hm u (sphere_subset_closedBall hu))
      linarith [h₁.2.2]
  intro z hz w hw' hzw
  obtain ⟨hz₁, hz₂, -⟩ := hin z (hb z hz)
  obtain ⟨hw₁, hw₂, -⟩ := hin w (hb w hw')
  have harg (u : ℂ) (hu : 0 < u.im) : 0 ≤ (shift u).arg := by
    rw [shift, ite_eq_left hu, arg_nonneg_iff, add_im, I_im]
    linarith
  have ha : |(shift z).arg - (shift w).arg| ≤ 3 * Real.pi / 2 := by
    have h₁ := harg z hz₁
    have h₂ := harg w hw₁
    have h₃ := arg_le_pi (shift z)
    have h₄ := arg_le_pi (shift w)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu := unwrap hz₂ hw₂ hzw ha
  rw [shift, shift, ite_eq_left hz₁, ite_eq_left hw₁] at hu
  have hv : errorTerm W w - errorTerm W z = z - w := by linear_combination -hu
  have hl := (convex_ball c (t / 4)).norm_image_sub_le_of_norm_deriv_le hd he hz hw'
  rw [hv, norm_sub_rev w z] at hl
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - w)]))

private lemma shift_dist (z : ℂ) : ‖shift z - z‖ = 1 := by
  unfold shift
  split <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

private lemma singleton_native (hw : Sewn W) : ∃ t : ℝ, 0 < t ∧
    (∀ z, join W z = join W (t * I) → z = t * I) ∧
    InjOn (join W) (ball (t * I) (t / 4)) := by
  obtain ⟨R, hR, hr⟩ := accurate_eventually hw
  obtain ⟨K, hK, hk⟩ := hw.upper_bound
  obtain ⟨T, ht⟩ := hw.lower_bound
  have ha : 0 < β.re := by linarith [beta_bounds.1]
  have hA : 0 < argumentFactor := Real.exp_pos _
  obtain ⟨t, ht₀, ht₁, ht₂, ht₃⟩ := ((eventually_ge_atTop (64 : ℝ)).and
    ((eventually_ge_atTop (2 * R)).and ((eventually_ge_atTop T).and
      ((tendsto_rpow_atTop ha).eventually_gt_atTop
        (2 * argumentFactor * (K * (R + 1) ^ β.re)))))).exists
  have ht' : 0 < t := by linarith
  let c := (t : ℂ) * I
  have hn : ‖c‖ = t := by simp [c, abs_of_pos ht']
  have hi := close_injective hw hr ht₀ ht₁
  refine ⟨t, ht', fun z he => ?_, hi⟩
  have hz : R ≤ ‖z‖ := by
    by_contra! h
    have hsm : ‖join W z‖ ≤ K * (R + 1) ^ β.re := (hk z).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        ((shift_bounds z).2.2.trans (by linarith)) ha.le) (by linarith))
    have hl := ht c (by linarith)
    rw [hn, ← show join W z = join W c from he] at hl
    exact not_lt.mpr (hl.trans (mul_le_mul_of_nonneg_left hsm (by positivity))) ht₃
  have h₁ := hr z hz
  have h₂ := hr c (by linarith)
  have harg : (shift c).arg = Real.pi / 2 := by
    have heq : shift c = ((t + 1 : ℝ) : ℂ) * I := by
      rw [shift, ite_eq_left (by simpa [c] using ht')]
      simp [c, add_mul]
    rw [heq, arg_real_mul _ (by linarith), arg_I]
  have hu := unwrap h₁ h₂ he (by
    rw [harg]
    exact abs_le.mpr ⟨by linarith [neg_pi_lt_arg (shift z)], by linarith [arg_le_pi (shift z),
      Real.pi_pos]⟩)
  have h₃ : ‖shift z - shift c‖ ≤ ‖shift c‖ / 100 + ‖shift z‖ / 100 := by
    rw [show shift z - shift c = errorTerm W c - errorTerm W z by linear_combination hu]
    exact (norm_sub_le _ _).trans (add_le_add h₂.2.2 h₁.2.2)
  have h₄ : ‖shift c‖ ≤ t + 1 := hn ▸ (shift_bounds c).2.2
  have h₅ : ‖shift z‖ ≤ ‖shift z - shift c‖ + ‖shift c‖ := norm_le_norm_sub_add _ _
  have h₆ := dist_triangle4 z (shift z) (shift c) c
  simp only [dist_eq_norm, norm_sub_rev z (shift z), shift_dist] at h₆
  have hnear : z ∈ ball c (t / 4) := by rw [mem_ball, dist_eq_norm]; linarith
  exact hi hnear (mem_ball_self (by positivity)) he

/-- A sewn pair has a singleton fiber with an injective neighborhood of its preimage. -/
theorem Sewn.singleton (hw : Sewn W) : ∃ p : ℝ × ℝ,
    (∀ q, physical seam W q = physical seam W p → q = p) ∧
    ∃ s ∈ 𝓝 p, InjOn (physical seam W) s := by
  obtain ⟨t, ht, hu, hi⟩ := singleton_native hw
  let p := ((0 : ℝ), t)
  have hpt : nativePoint p = t * I := by
    simp [nativePoint, p, ht, point, mk_eq_add_mul_I]
  refine ⟨p, ?_, nativePoint ⁻¹' ball (t * I) (t / 4), ?_, ?_⟩
  · intro q he
    rw [physical_eq, physical_eq, hpt] at he
    exact native_bijective.1 ((hu _ he).trans hpt.symm)
  · have h : ContinuousAt nativePoint p := by
      apply (point_continuous continuous_id).continuousAt.congr
      filter_upwards [(continuous_snd.tendsto p).eventually (eventually_gt_nhds ht)] with u hu'
      exact (ite_eq_left hu').symm
    exact h.preimage_mem_nhds (by rw [hpt]; exact ball_mem_nhds _ (by positivity))
  · intro u hu' v hv he
    rw [physical_eq, physical_eq] at he
    exact native_bijective.1 (hi hu' hv he)

end MathlibExt.Analysis.BankLaine
