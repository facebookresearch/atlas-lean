/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.UnivalentLogEnergy
import MathlibExt.Analysis.Complex.UnivalentDistortion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dilation and maximum modulus for the logarithmic energy

Write a normalized univalent map as `f(z) = z exp(g(z))` on the open unit disk,
with `g` holomorphic and `g(0) = 0`. For `1/2 ≤ R < 1`, bound the energy of the
dilation `G(z) = g(Rz)` using a value of `G` at a point of modulus at most `R`.
-/

public section

open Set Metric MeasureTheory Real
open MathlibExt.Analysis.UnivalentClassSShared

namespace Complex

variable {f g : ℂ → ℂ} {R : ℝ}

/-- Suppose `f` is normalized univalent, `g` is holomorphic on the open unit disk,
and `f(z) = z exp(g(z))` there. There is a constant `D ≥ 1` such that
`‖g'(z)‖ ≤ D / (1 - ‖z‖)` throughout that disk. -/
theorem exists_regularPart_deriv_bound (hf : IsNormalizedUnivalent f)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ D / (1 - ‖z‖) := by
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hg.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball (by norm_num)))
  refine ⟨max C 14, le_max_of_le_right (by norm_num), fun z hz => ?_⟩
  have hz1 := mem_ball_zero_iff.mp hz
  have hd := sub_pos.mpr hz1
  by_cases h : ‖z‖ ≤ 1 / 2
  · refine (hc z (mem_closedBall_zero_iff.mpr h)).trans ((le_max_left C 14).trans ?_)
    exact le_div_self (by positivity) hd (by linarith [norm_nonneg z])
  have hp : 0 < ‖z‖ := by linarith
  have H := logDeriv_eq_of_log_regularPart hg he hz (norm_pos_iff.mp hp)
  have hq : deriv g z = deriv f z / f z - z⁻¹ := by
    apply mul_left_cancel₀ (norm_pos_iff.mp hp)
    rw [mul_sub, H, mul_inv_cancel₀ (norm_pos_iff.mp hp), add_sub_cancel_right]
  rw [hq]
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_logDeriv_le_of_normalizedUnivalent hf hz (by linarith))
    (show ‖z⁻¹‖ ≤ 2 by rw [norm_inv, inv_le_iff_one_le_mul₀ hp]; linarith)).trans ?_)
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  exact le_max_of_le_right (by linarith)

private lemma dilation_maps (hr : 0 < R) :
    (fun z : ℂ => (R : ℂ) * z) '' closedBall 0 1 = closedBall (0 : ℂ) R := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)
  · intro hz
    refine ⟨z / R, ?_, mul_div_cancel₀ z (ofReal_ne_zero.mpr hr.ne')⟩
    rw [mem_closedBall_zero_iff, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_le_one hr]
    exact mem_closedBall_zero_iff.mp hz

/-- If `g` is holomorphic on the open unit disk and `0 < R < 1`, the integral of the
squared derivative modulus of `z ↦ g(Rz)` on the closed unit disk equals the integral
of `‖g'‖²` on the closed disk of radius `R` about zero. -/
theorem integral_norm_deriv_sq_dilate (hg : DifferentiableOn ℂ g (ball 0 1))
    (hr : 0 < R) (hr1 : R < 1) :
    ∫ z in closedBall (0 : ℂ) 1, ‖deriv (fun t : ℂ => g (R * t)) z‖ ^ 2 =
      ∫ z in closedBall (0 : ℂ) R, ‖deriv g z‖ ^ 2 := by
  let d := fun z : ℂ => (R : ℂ) * z
  have hd (z : ℂ) : HasDerivAt d (R : ℂ) z := by
    simpa [d] using (hasDerivAt_id' z).const_mul (R : ℂ)
  have hi : InjOn d (closedBall 0 1) := fun _ _ _ _ h =>
    mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') h
  rw [← dilation_maps hr, integral_image_eq_integral_norm_deriv_sq_mul measurableSet_closedBall
    (fun z _ => (hd z).differentiableAt) hi]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  have hm : d z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
    (dilation_maps hr ▸ (show d z ∈ d '' closedBall 0 1 from mem_image_of_mem d hz))
  have he : HasDerivAt (fun t : ℂ => g (R * t)) (deriv g (d z) * R) z :=
    (hg.hasDerivAt (isOpen_ball.mem_nhds hm)).comp z (hd z)
  rw [he.deriv, norm_mul, mul_pow, (hd z).deriv, mul_comm]

/-- Suppose `f` is normalized univalent, `g` is holomorphic on the open unit disk,
`g(0) = 0`, and `f(z) = z exp(g(z))` there. There is a real constant `C` such that
for every `1/2 ≤ R < 1`, the map `G(z) = g(Rz)` is analytic on a neighborhood of
the closed unit disk and the integral of `‖G'‖²` over that disk divided by `π` is at
most `2 Re G(w) + C` for some `‖w‖ ≤ R`. -/
theorem exists_dilated_energy_bound (hf : IsNormalizedUnivalent f)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z)) :
    ∃ C : ℝ, ∀ R : ℝ, 1 / 2 ≤ R → R < 1 →
      AnalyticOnNhd ℂ (fun z : ℂ => g (R * z)) (closedBall 0 1) ∧
      ∃ w : ℂ, ‖w‖ ≤ R ∧
        (∫ z in closedBall (0 : ℂ) 1, ‖deriv (fun t : ℂ => g (R * t)) z‖ ^ 2) / π ≤
          2 * (g (R * w)).re + C := by
  obtain ⟨D, hD, hd⟩ := exists_regularPart_deriv_bound hf hg he
  obtain ⟨C, hC⟩ := exists_log_regularPart_energy_bound hf hg he
  refine ⟨2 * D + C / π, fun R hr hr1 => ?_⟩
  have hr0 : 0 < R := by linarith
  have hm (z : ℂ) (hz : ‖z‖ ≤ 1) : (R : ℂ) * z ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le hz
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => g (R * z)) (closedBall 0 1) := by
    intro z hz
    have h := hg.analyticOnNhd isOpen_ball _
      (closedBall_subset_ball hr1 (hm z (mem_closedBall_zero_iff.mp hz)))
    exact h.comp (analyticAt_const.mul analyticAt_id)
  refine ⟨ha, ?_⟩
  have hc : ContinuousOn (fun z : ℂ => (g (R * z)).re) (closedBall 0 R) :=
    continuous_re.comp_continuousOn (ha.continuousOn.mono (closedBall_subset_closedBall hr1.le))
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hr0.le
  obtain ⟨w, hw, hwmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0, h0⟩ hc
  refine ⟨w, mem_closedBall_zero_iff.mp hw, ?_⟩
  have hpos : 0 ≤ (g (R * w)).re := by simpa [hg0] using hwmax h0
  have hM (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : ‖f z‖ ≤ rexp ((g (R * w)).re + D) := by
    have hn := mem_closedBall_zero_iff.mp hz
    have hz1 := hn.trans hr1.le
    have hz' := hm z hz1
    have hd' (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) R) : ‖deriv g x‖ ≤ D / (1 - R) :=
      (hd x (closedBall_subset_ball hr1 hx)).trans (div_le_div_of_nonneg_left (by linarith)
        (sub_pos.mpr hr1) (sub_le_sub_left (mem_closedBall_zero_iff.mp hx) _))
    have hv := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hg.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 hx)))
      hd' hz' hz
    have hdist : ‖z - R * z‖ ≤ 1 - R := by
      rw [← one_sub_mul, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hr1)]
      exact mul_le_of_le_one_right (sub_pos.mpr hr1).le hz1
    have hle := hv.trans (mul_le_mul_of_nonneg_left hdist
      (div_nonneg (by linarith) (sub_pos.mpr hr1).le))
    rw [div_mul_cancel₀ _ (sub_pos.mpr hr1).ne'] at hle
    have hdiff := (re_le_norm _).trans hle
    rw [sub_re] at hdiff
    rw [he z (closedBall_subset_ball hr1 hz), norm_mul, norm_exp]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hz1).trans (Real.exp_le_exp.mpr ?_)
    exact (sub_le_iff_le_add'.mp hdiff).trans (add_le_add_left (hwmax hz) _)
  have hb := hC R _ hr hr1 (Real.one_le_exp_iff.mpr (by linarith)) hM
  rw [Real.log_exp] at hb
  rw [integral_norm_deriv_sq_dilate hg hr0 hr1]
  refine (div_le_div_of_nonneg_right hb pi_pos.le).trans_eq ?_
  field_simp
  ring

end Complex
