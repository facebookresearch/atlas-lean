/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.ReversingMyxobacteria
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.Analysis.Complex.RectilinearCycle

/-! # Tests for the hydrodynamic limit of reversing myxobacteria -/

namespace DomainsTest.Biology.ReversingMyxobacteria

open WantedExt.Biology.ReversingMyxobacteriaWanted
open MeasureTheory Filter Topology Set Real

-- Reversal is forbidden up to the end of the refractory period, and allowed after it.
example (σ : ℝ) : reversalRate id σ 1 = 0 ∧ reversalRate id σ 2 = σ := by
  norm_num [reversalRate]

-- The weight vanishes on the singular rays and takes the same value in both directions of the axis.
example (d : ℝ) : weight d (π / 2) = 0 ∧ weight d π = weight d 0 := by
  simp [weight]

-- The two half-circles of an axis contain its two directions, and no singular ray.
example : (0 : ℝ) ∈ halfCircle 1 0 ∧ π ∈ halfCircle (-1) 0 ∧
    π / 2 ∉ halfCircle 1 0 ∪ halfCircle (-1) 0 := by
  simp [halfCircle, pi_pos, pi_nonneg]

-- The position field has divergence two.
example (x : Position) : divergence id x = 2 := by
  simp only [divergence, id_eq, deriv_id'']
  norm_num

/-! ### A stationary state with two equal populations -/

/-- The age density of a stationary population that reverses at rate one after the refractory
period. -/
noncomputable def ages (s : ℝ) : ℝ := min 1 (exp (1 - s))

/-- Two equal stationary populations that glide in opposite directions along the first axis. -/
noncomputable def state : Distribution := fun _ θ s _ => ages s * weight 1 θ

theorem weight_eq : weight 1 = fun θ => expNegInvGlue (cos θ) + expNegInvGlue (-cos θ) := by
  funext θ
  rcases lt_trichotomy (cos θ) 0 with h | h | h
  · simp [weight, expNegInvGlue, h.ne, h.le, h.not_ge, abs_of_neg h, neg_div, one_div]
  · simp [weight, h]
  · simp [weight, expNegInvGlue, h.ne', h.le, h.not_ge, abs_of_pos h, neg_div, one_div]

theorem weight_eq_abs (θ : ℝ) : weight 1 θ = expNegInvGlue |cos θ| := by
  by_cases h : cos θ = 0
  · simp [weight, h]
  · simp [weight, expNegInvGlue, h, neg_div, one_div]

theorem weight_pos {θ : ℝ} (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < weight 1 θ := by
  rw [weight_eq_abs]
  exact expNegInvGlue.pos_of_pos (abs_pos.2 (cos_pos_of_mem_Ioo hθ).ne')

theorem contDiff_weight : ContDiff ℝ 2 (weight 1) := by
  rw [weight_eq]
  exact (expNegInvGlue.contDiff.comp contDiff_cos).add
    (expNegInvGlue.contDiff.comp contDiff_cos.neg)

theorem weight_nonneg (θ : ℝ) : 0 ≤ weight 1 θ := by
  rw [weight_eq]
  exact add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem weight_le_one (θ : ℝ) : weight 1 θ ≤ 1 := by
  unfold weight
  split_ifs
  · exact zero_le_one
  · exact exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem weight_add_pi (θ : ℝ) : weight 1 (θ + π) = weight 1 θ := by
  simp [weight, cos_add_pi]

theorem flux_eq_zero (θ : ℝ) :
    (SignType.sign (cos θ) : ℝ) * sin θ * weight 1 θ + cos θ ^ 2 * deriv (weight 1) θ = 0 := by
  have key (a : ℝ) (ha : 0 < a * cos θ) (ha' : a = 1 ∨ a = -1) :
      deriv (weight 1) θ = -(a * sin θ / cos θ ^ 2) * weight 1 θ := by
    have hw (ψ : ℝ) (hψ : 0 < a * cos ψ) : weight 1 ψ = exp (-(a * cos ψ)⁻¹) := by
      have hne : cos ψ ≠ 0 := fun h => by simp [h] at hψ
      have habs : |cos ψ| = a * cos ψ := by
        rcases ha' with rfl | rfl
        · rw [one_mul] at hψ ⊢
          exact abs_of_pos hψ
        · rw [neg_one_mul] at hψ ⊢
          exact abs_of_neg (by linarith)
      rw [weight, ite_eq_right hne, one_mul, habs, neg_div, one_div]
    have hd : HasDerivAt (fun ψ => exp (-(a * cos ψ)⁻¹))
        (exp (-(a * cos θ)⁻¹) * (-(-(a * -sin θ) / (a * cos θ) ^ 2))) θ :=
      (((hasDerivAt_cos θ).const_mul a).fun_inv ha.ne').fun_neg.exp
    have hev : weight 1 =ᶠ[𝓝 θ] fun ψ => exp (-(a * cos ψ)⁻¹) := by
      have hc : Continuous fun ψ => a * cos ψ := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ha)] with ψ hψ using hw ψ hψ
    rw [hev.deriv_eq, hd.deriv, hw θ ha]
    have hne : cos θ ≠ 0 := fun h => by simp [h] at ha
    rcases ha' with rfl | rfl <;> field_simp
  rcases lt_trichotomy (cos θ) 0 with h | h | h
  · have := h.ne
    rw [key (-1) (by linarith) (Or.inr rfl), sign_neg h, SignType.coe_neg_one]
    field_simp
    ring
  · simp [h]
  · have := h.ne'
    rw [key 1 (by linarith) (Or.inl rfl), sign_pos h, SignType.coe_one]
    field_simp
    ring

theorem ages_nonneg (s : ℝ) : 0 ≤ ages s := le_min zero_le_one (exp_pos _).le

theorem continuous_ages : Continuous ages := by
  unfold ages
  fun_prop

theorem ages_eventually {s : ℝ} (hs : s ≠ 1) :
    (s < 1 ∧ ages =ᶠ[𝓝 s] fun _ => 1) ∨ (1 < s ∧ ages =ᶠ[𝓝 s] fun s => exp (1 - s)) := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine Or.inl ⟨h, ?_⟩
    filter_upwards [gt_mem_nhds h] with r hr
    exact min_eq_left (one_le_exp (by linarith))
  · refine Or.inr ⟨h, ?_⟩
    filter_upwards [lt_mem_nhds h] with r hr
    exact min_eq_right (exp_le_one_iff.2 (by linarith))

theorem deriv_ages {s : ℝ} (hs : s ≠ 1) : deriv ages s = -(if 1 < s then 1 else 0) * ages s := by
  rcases ages_eventually hs with ⟨h, he⟩ | ⟨h, he⟩
  · simp [he.deriv_eq, h.not_gt]
  · have hd : HasDerivAt (fun s => exp (1 - s)) (exp (1 - s) * -1) s :=
      ((hasDerivAt_id s).const_sub 1).exp
    rw [he.deriv_eq, hd.deriv, he.eq_of_nhds, ite_eq_left h]
    ring

theorem contDiffAt_ages {s : ℝ} (hs : s ≠ 1) : ContDiffAt ℝ 1 ages s := by
  rcases ages_eventually hs with ⟨-, he⟩ | ⟨-, he⟩
  · exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((contDiff_const.sub contDiff_id).exp).contDiffAt.congr_of_eventuallyEq he

theorem integrableOn_ages : IntegrableOn ages (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (exp 1)).mono'
    continuous_ages.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [norm_of_nonneg (ages_nonneg s), ← exp_add, ← sub_eq_add_neg]
  exact min_le_right _ _

theorem integrableOn_reversing_ages :
    IntegrableOn (fun s => (if 1 < s then 1 else 0) * ages s) (Ioi 0) := by
  refine integrableOn_ages.mono' ((Measurable.ite measurableSet_Ioi measurable_const
    measurable_const).mul continuous_ages.measurable).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_of_nonneg (ages_nonneg s)]
  exact mul_le_of_le_one_left (ages_nonneg s) (by split_ifs <;> simp)

theorem integral_reversing_ages :
    ∫ s in Ioi (0 : ℝ), (if 1 < s then 1 else 0) * ages s = 1 := by
  have h : ∀ s, (if 1 < s then 1 else 0) * ages s =
      (Ioi (1 : ℝ)).indicator (fun s => exp 1 * exp (-s)) s := fun s => by
    by_cases hs : 1 < s
    · rw [ite_eq_left hs, one_mul, indicator_of_mem (mem_Ioi.2 hs), ← exp_add, ← sub_eq_add_neg]
      exact min_eq_right (exp_le_one_iff.2 (by linarith))
    · rw [ite_eq_right hs, zero_mul, indicator_of_notMem hs]
  simp only [h]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one,
    integral_const_mul, integral_exp_neg_Ioi, ← exp_add, add_neg_cancel, exp_zero]

theorem alignmentFlux_state (x : Position) (θ s t : ℝ) :
    alignmentFlux 1 state (fun _ _ => 0) x θ s t = 0 := by
  have h : deriv (fun α => state x α s t) θ = ages s * deriv (weight 1) θ :=
    deriv_const_mul_field _
  rw [alignmentFlux, h]
  simp only [state, sub_zero, one_mul]
  linear_combination ages s * flux_eq_zero θ

theorem alignment_state (x : Position) (θ s t : ℝ) :
    alignment 1 state (fun _ _ => 0) x θ s t = 0 := by
  simp only [alignment, alignmentFlux_state, deriv_const]

theorem residual_state (x : Position) (θ : ℝ) {s : ℝ} (hs : s ≠ 1) (t : ℝ) :
    residual 1 1 (fun _ => 1) state (fun _ _ => 0) x θ s t = 0 := by
  have h : deriv (fun α => state x θ α t) s = deriv ages s * weight 1 θ :=
    deriv_mul_const_field _
  have hrev : reversal (fun _ => 1) state (fun _ _ => 0) x θ s t =
      -(if 1 < s then 1 else 0) * state x θ s t := by
    rcases lt_trichotomy (cos θ) 0 with hθ | hθ | hθ
    · simp [reversal, reversalRate, hθ, hθ.not_gt]
    · simp [reversal, state, weight, hθ]
    · simp [reversal, reversalRate, hθ, hθ.not_gt]
  rw [WantedExt.Biology.ReversingMyxobacteriaWanted.residual, hrev, transport, h, deriv_ages hs]
  simp only [state, divergence, deriv_const]
  ring

theorem integral_cos_two_mul_weight_pos : 0 < ∫ θ in (-π)..π, cos (2 * θ) * weight 1 θ := by
  have hsq : cos (π / 4) ^ 2 = 1 / 2 := by
    rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have h0 : ∫ θ in (-π)..π, cos (2 * θ) * weight 1 (π / 4) = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_left _ two_ne_zero]
    simp
  have hc : Continuous fun θ => cos (2 * θ) * weight 1 θ :=
    (by fun_prop : Continuous fun θ : ℝ => cos (2 * θ)).mul contDiff_weight.continuous
  have hc' : Continuous fun θ => cos (2 * θ) * weight 1 (π / 4) := by fun_prop
  have hpos : 0 < ∫ θ in (-π)..π, (cos (2 * θ) * weight 1 θ - cos (2 * θ) * weight 1 (π / 4)) := by
    refine intervalIntegral.integral_pos (by linarith [pi_pos]) (hc.sub hc').continuousOn
      (fun θ _ => ?_) ⟨0, ⟨by linarith [pi_pos], pi_nonneg⟩, ?_⟩
    · rw [← mul_sub, weight_eq_abs, weight_eq_abs, cos_two_mul]
      rcases le_total (cos (π / 4) ^ 2) (cos θ ^ 2) with h | h
      · exact mul_nonneg (by linarith) (sub_nonneg.2 (expNegInvGlue.monotone (sq_le_sq.1 h)))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (sub_nonpos.2 (expNegInvGlue.monotone (sq_le_sq.1 h)))
    · have h2 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have h3 : 1 < (cos (π / 4))⁻¹ := (one_lt_inv₀ h2).2 (by nlinarith)
      simp only [mul_zero, cos_zero, one_mul, sub_pos, weight, one_ne_zero, h2.ne', ite_false,
        abs_one, abs_of_pos h2, exp_lt_exp, neg_div, one_div, neg_lt_neg_iff, inv_one]
      exact h3
  rwa [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), h0,
    sub_zero] at hpos

theorem integral_ages_pos : 0 < ∫ s in Ioi (0 : ℝ), ages s := by
  refine zero_lt_one.trans_le (integral_reversing_ages.symm.le.trans ?_)
  exact integral_mono integrableOn_reversing_ages integrableOn_ages fun s =>
    mul_le_of_le_one_left (ages_nonneg s) (by split_ifs <;> norm_num)

theorem isNematicDirection_state : IsNematicDirection state (fun _ _ => 0) := by
  intro x t _
  have h (q : ℝ → ℝ) : ∫ s in Ioi (0 : ℝ), ∫ θ in (-π)..π, q θ * state x θ s t =
      (∫ s in Ioi (0 : ℝ), ages s) * ∫ θ in (-π)..π, q θ * weight 1 θ := by
    simp only [state, mul_left_comm _ (ages _), intervalIntegral.integral_const_mul]
    exact integral_mul_const _ _
  have hs : ∫ θ in (-π)..π, sin (2 * θ) * weight 1 θ = 0 :=
    Complex.odd_integral_eq_zero (fun θ => by
      rw [mul_neg, sin_neg, neg_mul, weight, weight, cos_neg]) π
  have hJ := mul_pos integral_ages_pos integral_cos_two_mul_weight_pos
  simp only [nematicCurrent, h (fun θ => cos (2 * θ)), h (fun θ => sin (2 * θ)), hs, mul_zero,
    cos_zero, sin_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sqrt_sq hJ.le]
  exact ⟨hJ, trivial, trivial⟩

theorem renewal_integrand_state (x : Position) (θ s t : ℝ) :
    ((if cos (θ - 0) < 0 then
        reversalRate (fun _ => 1) (kineticMass (-1) state (fun _ _ => 0) x t) s else 0) +
      if 0 < cos (θ - 0) then
        reversalRate (fun _ => 1) (kineticMass 1 state (fun _ _ => 0) x t) s else 0) *
      state x (θ + π) s t = (if 1 < s then 1 else 0) * ages s * weight 1 θ := by
  rw [state, weight_add_pi, mul_assoc]
  rcases lt_trichotomy (cos θ) 0 with hθ | hθ | hθ
  · simp [reversalRate, hθ, hθ.not_gt]
  · simp [weight, hθ]
  · simp [reversalRate, hθ, hθ.not_gt]

theorem solvesKinetic_state (ε : ℝ) :
    SolvesKinetic 1 1 1 ε (fun _ => 1) state (fun _ _ => 0) := by
  refine ⟨isNematicDirection_state, fun x θ s t _ hs _ _ => ?_, fun x θ t _ => ?_⟩
  · rw [alignment_state, zero_add, sub_eq_zero.1 (residual_state x θ hs t)]
  · simp only [incoming, renewal_integrand_state]
    rw [integral_mul_const, integral_reversing_ages, state, ages,
      min_eq_left (one_le_exp (by norm_num)), one_mul, one_mul]

theorem regular_state : Regular 1 state (fun _ _ => 0) := by
  refine ⟨fun x θ s t _ _ => mul_nonneg (ages_nonneg s) (weight_nonneg θ), fun x s t _ _ θ => ?_,
    contDiffOn_const, fun s _ => ?_, fun p hp => ContDiffAt.contDiffWithinAt ?_,
    fun x θ t _ => ?_, fun x s t _ _ => ?_, fun x t _ => ?_⟩
  · simp [state, weight]
  · exact (contDiff_const.mul (contDiff_weight.comp (contDiff_snd.comp contDiff_fst))).contDiffOn
  · exact ((contDiffAt_ages hp.2.1).comp p (contDiff_snd.comp contDiff_fst).contDiffAt).mul
      ((contDiff_weight.of_le one_le_two).comp
        (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).contDiffAt
  · exact (continuous_ages.mul continuous_const).continuousOn
  · simp only [alignmentFlux_state]
    exact continuous_const
  · refine ⟨univ, isOpen_univ, mem_univ _, ages, integrableOn_ages, fun p _ _ s _ θ => ?_⟩
    simp only [state, deriv_const, abs_zero, add_zero]
    rw [abs_of_nonneg (mul_nonneg (ages_nonneg s) (weight_nonneg θ))]
    exact mul_le_of_le_one_right (ages_nonneg s) (weight_le_one θ)

theorem projectionIntegrable_state :
    ProjectionIntegrable 1 1 1 (fun _ => 1) state (fun _ _ => 0) := by
  intro x t _
  refine ⟨fun s _ hs => ?_, ?_, ?_, fun θ => ?_⟩
  · simp only [alignment_state, residual_state x _ hs t, mul_zero]
    exact ⟨integrableOn_zero, integrableOn_zero, integrableOn_zero, integrableOn_zero⟩
  · simp only [alignment_state, mul_zero, intervalIntegral.integral_zero]
    exact integrableOn_zero
  · refine (integrable_zero ℝ ℝ _).congr (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with s hs
    simp only [residual_state x _ hs t, mul_zero, intervalIntegral.integral_zero]
    rfl
  · simp only [renewal_integrand_state]
    exact integrableOn_reversing_ages.mul_const _

theorem isFormalLimit_state : IsFormalLimit 1 1 1 (fun _ => 1) (fun _ => state)
    (fun _ _ _ => 0) state (fun _ _ => 0) := by
  intro x t _
  refine ⟨tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds, fun θ s _ hs _ =>
    ⟨tendsto_const_nhds, ?_⟩, fun _ _ _ _ _ => tendsto_const_nhds, tendsto_const_nhds,
    fun _ => tendsto_const_nhds⟩
  simp only [residual_state x θ hs t, mul_zero]
  exact tendsto_const_nhds

/-! ### The common denominator of the coefficients at `d = 1` -/

/-- The integrand of `gQuadrant 1`, written with the angular weight. -/
noncomputable def ratio (β : ℝ) : ℝ :=
  (∫ α in β..(π / 2), sin (2 * α) * weight 1 α) / (cos β ^ 2 * weight 1 β)

theorem ratio_mem {β : ℝ} (hβ : β ∈ Ioo 0 (π / 2)) : ratio β ∈ Ioc 0 1 := by
  have hc : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩
  have hw : 0 < weight 1 β := weight_pos ⟨by linarith [hβ.1, pi_pos], hβ.2⟩
  have hs {α : ℝ} (hα : α ∈ Icc β (π / 2)) : 0 ≤ sin (2 * α) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1, hβ.1]) (by linarith [hα.2])
  have hK : Continuous fun α => sin (2 * α) * weight 1 α :=
    (by fun_prop : Continuous fun α : ℝ => sin (2 * α)).mul contDiff_weight.continuous
  constructor
  · refine div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on (hK.intervalIntegrable _ _)
      (fun α hα => mul_pos (sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hβ.1])
        (by linarith [hα.2])) (weight_pos ⟨by linarith [hα.1, hβ.1, pi_pos], hα.2⟩)) hβ.2)
      (by positivity)
  · refine (div_le_one (by positivity)).2 ?_
    calc _ ≤ ∫ α in β..(π / 2), sin (2 * α) * weight 1 β := by
          refine intervalIntegral.integral_mono_on hβ.2.le (hK.intervalIntegrable _ _)
            ((by fun_prop : Continuous fun α => sin (2 * α) * weight 1 β).intervalIntegrable _ _)
            fun α hα => mul_le_mul_of_nonneg_left ?_ (hs hα)
          rw [weight_eq_abs, weight_eq_abs, abs_of_pos hc, abs_of_nonneg
            (cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, hβ.1, pi_pos], hα.2⟩)]
          exact expNegInvGlue.monotone (cos_le_cos_of_nonneg_of_le_pi hβ.1.le
            (by linarith [hα.2, pi_pos]) hα.1)
      _ = cos β ^ 2 * weight 1 β := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_comp_mul_left _ two_ne_zero, integral_sin,
            mul_div_cancel₀ _ two_ne_zero, cos_pi, cos_two_mul]
          simp only [smul_eq_mul]
          ring

theorem intervalIntegrable_ratio : IntervalIntegrable ratio volume 0 (π / 2) := by
  have hN : Continuous fun β => ∫ α in β..(π / 2), sin (2 * α) * weight 1 α := by
    simp_rw [intervalIntegral.integral_symm (π / 2)]
    exact (intervalIntegral.continuous_primitive (fun a b => ((by fun_prop :
      Continuous fun α : ℝ => sin (2 * α)).mul contDiff_weight.continuous).intervalIntegrable
        a b) _).neg
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  refine IntegrableOn.of_bound (C := 1) measure_Ioo_lt_top (Measurable.aestronglyMeasurable
    (hN.measurable.div ((by fun_prop : Measurable fun β : ℝ => cos β ^ 2).mul
      contDiff_weight.continuous.measurable)))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ => ?_)
  rw [norm_of_nonneg (ratio_mem hβ).1.le]
  exact (ratio_mem hβ).2

theorem gQuadrant_eq {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    gQuadrant 1 θ = -∫ β in (0 : ℝ)..θ, ratio β := by
  have hw {α : ℝ} (h0 : 0 ≤ α) (h : α < π / 2) : exp (-1 / (1 * cos α)) = weight 1 α := by
    have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    rw [weight, ite_eq_right hc.ne', abs_of_pos hc]
  refine congrArg Neg.neg (intervalIntegral.integral_congr fun β hβ => ?_)
  rw [uIcc_of_le hθ.1] at hβ
  have hN : ∫ α in β..(π / 2), sin (2 * α) * exp (-1 / (1 * cos α)) =
      ∫ α in β..(π / 2), sin (2 * α) * weight 1 α := by
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [uIcc_of_le (hβ.2.trans hθ.2)] at hα
    rcases hα.2.eq_or_lt with rfl | h
    · simp only [mul_div_cancel₀ π two_ne_zero, sin_pi, zero_mul]
    · simp only [hw (hβ.1.trans hα.1) h]
  simp only [hN, ratio]
  rcases (hβ.2.trans hθ.2).eq_or_lt with rfl | h
  · simp
  · rw [hw hβ.1 h]

theorem integral_weight_pos {a : ℝ} (ha : -(π / 2) ≤ a) (ha' : a < π / 2) :
    0 < ∫ θ in a..(π / 2), weight 1 θ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (contDiff_weight.continuous.intervalIntegrable _ _)
    (fun _ hθ => weight_pos ⟨ha.trans_lt hθ.1, hθ.2⟩) ha'

theorem denominator_ne_zero :
    average 1 (fun θ => gQuadrant 1 θ * sin θ / cos θ ^ 2) ≠ 0 := by
  have hsub {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) : IntervalIntegrable ratio volume 0 θ :=
    intervalIntegrable_ratio.mono_set (by
      rw [uIcc_of_le hθ.1, uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_right hθ.2)
  have hanti : AntitoneOn (gQuadrant 1) (uIcc 0 (π / 2)) := by
    rw [uIcc_of_le (by positivity)]
    intro a ha b hb hab
    rw [gQuadrant_eq ha, gQuadrant_eq hb, neg_le_neg_iff]
    refine intervalIntegral.integral_mono_interval le_rfl ha.1 hab
      (ae_restrict_of_forall_mem measurableSet_Ioc fun β hβ => ?_) (hsub hb)
    rcases (hβ.2.trans hb.2).eq_or_lt with rfl | h
    · simp [ratio]
    · exact (ratio_mem ⟨hβ.1, h⟩).1.le
  have hneg {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : gQuadrant 1 θ < 0 := by
    rw [gQuadrant_eq ⟨hθ.1.le, hθ.2.le⟩, neg_lt_zero]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hsub ⟨hθ.1.le, hθ.2.le⟩)
      (fun β hβ => (ratio_mem ⟨hβ.1, hβ.2.trans hθ.2⟩).1) hθ.1
  have hd : Continuous (deriv (weight 1)) := contDiff_weight.continuous_deriv (by norm_num)
  have hP {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : gQuadrant 1 θ * deriv (weight 1) θ =
      -(gQuadrant 1 θ * sin θ / cos θ ^ 2 * weight 1 θ) := by
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have h := flux_eq_zero θ
    rw [sign_pos hc, SignType.coe_one, one_mul] at h
    field_simp
    linear_combination gQuadrant 1 θ * h
  have hpos : 0 < ∫ θ in (0 : ℝ)..(π / 2), gQuadrant 1 θ * deriv (weight 1) θ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hanti.intervalIntegrable.mul_continuousOn hd.continuousOn) (fun θ hθ => ?_) (by positivity)
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hw : 0 < weight 1 θ := weight_pos ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    rw [hP hθ, mul_div_assoc, mul_assoc, neg_mul_eq_neg_mul]
    exact mul_pos (neg_pos.2 (hneg hθ)) (by positivity)
  have hI : ∫ θ in (0 : ℝ)..(π / 2), gQuadrant 1 θ * sin θ / cos θ ^ 2 * weight 1 θ =
      -∫ θ in (0 : ℝ)..(π / 2), gQuadrant 1 θ * deriv (weight 1) θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ => by
      simp only [hP hθ, neg_neg]
  rw [WantedExt.Biology.ReversingMyxobacteriaWanted.average, hI]
  exact div_ne_zero (neg_ne_zero.2 hpos.ne')
    (integral_weight_pos (by linarith [pi_pos]) (by positivity)).ne'

-- The limit theorem applies to the constant family at the stationary state, so its hypotheses are
-- consistent. The two populations of the limit have the expected age density.
example : ∃ rhoPlus rhoMinus : Density,
    (∀ x s t, 0 ≤ s → 0 < t → rhoPlus x s t = ages s * normalization 1 ∧
      rhoMinus x s t = ages s * normalization 1) ∧
    SolvesHydrodynamics 1 1 1 (fun _ => 1) rhoPlus rhoMinus (fun _ _ => 0) := by
  have hZ : 0 < normalization 1 := integral_weight_pos le_rfl (by linarith [pi_pos])
  obtain ⟨rhoPlus, rhoMinus, -, hF, -, hS⟩ := hydrodynamicLimit 1 1 1 one_pos one_pos one_pos
    (fun _ => 1) continuous_const (fun _ _ => zero_le_one) ⟨1, fun _ _ => le_rfl⟩ hZ
    (integral_weight_pos (by linarith [pi_pos]) (by positivity)) denominator_ne_zero
    (fun _ => state) (fun _ _ _ => 0) state (fun _ _ => 0) (fun ε _ => solvesKinetic_state ε)
    (fun _ _ => regular_state) (fun _ _ => projectionIntegrable_state) regular_state
    isNematicDirection_state projectionIntegrable_state
    (fun _ _ x t _ => ⟨fun a _ s _ _ => by simp [angularMass, alignment_state],
      by simp [orientationMoment, alignment_state]⟩) isFormalLimit_state
  refine ⟨rhoPlus, rhoMinus, fun x s t hs ht => ?_, hS⟩
  have h0 := hF x 0 s t hs ht
  have hπ := hF x π s t hs ht
  have hw : weight 1 0 ≠ 0 := by simp [weight]
  have hwπ : weight 1 π = weight 1 0 := by simp [weight]
  simp only [state, equilibrium, vonMises, sub_zero, cos_zero, cos_pi, hwπ] at h0 hπ
  norm_num at h0 hπ
  constructor
  · field_simp at h0
    linarith
  · field_simp at hπ
    linarith

end DomainsTest.Biology.ReversingMyxobacteria
