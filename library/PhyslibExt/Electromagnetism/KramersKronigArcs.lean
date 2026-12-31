/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.KramersKronigContour
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Semicircle estimates at the boundary and at infinity

These estimates control the inner and outer semicircle integrals separately.

## i. Overview

The angular measure has mass π independent of the radius. Continuity on the closed
upper half-plane controls the small arc uniformly in the angle. Power decay controls
the large one, since every point of that semicircle has norm at least `R - |ω|`.

## ii. Key results

* `inner_arc` gives the boundary value multiplied by π.
* `outer_arc` shows the closing contribution vanishes.

## iii. Table of contents

* A. Angular estimates
* B. The two independent limits

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

/-! ## A. Angular estimates -/

/-- Upper semicircles stay in the closed upper half-plane. -/
private lemma arc_upper (ω : ℝ) {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    0 ≤ ((ω : ℂ) + r * exp (θ * I)).im := by
  simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, exp_ofReal_mul_I_im,
    zero_mul, add_zero]
  exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hθ)

/-- Uniform error on a semicircle controls the angular integral. -/
private lemma arc_error (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im}) (ω : ℝ)
    {r δ : ℝ} (hr : 0 ≤ r) (c : ℂ)
    (h : ∀ θ ∈ Icc (0 : ℝ) π, ‖χ ((ω : ℂ) + r * exp (θ * I)) - c‖ ≤ δ) :
    ‖arc χ ω r - (π : ℂ) * c‖ ≤ δ * π := by
  have hf : ContinuousOn (fun θ : ℝ => χ ((ω : ℂ) + r * exp (θ * I))) [[0, π]] := by
    apply hc.comp (f := fun θ : ℝ => (ω : ℂ) + r * exp (θ * I))
    · fun_prop
    · rw [uIcc_of_le Real.pi_pos.le]
      exact fun _ hθ => arc_upper ω hr hθ
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π) (C := δ)
    (f := fun θ : ℝ => χ ((ω : ℂ) + r * exp (θ * I)) - c)
    (by
      rw [uIoc_of_le Real.pi_pos.le]
      exact fun θ hθ => h θ (Ioc_subset_Icc_self hθ))
  rw [intervalIntegral.integral_sub hf.intervalIntegrable
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
    real_smul, abs_of_pos Real.pi_pos] at bound
  exact bound

/-- The decay hypothesis also bounds the complete real axis. -/
public lemma boundary_bound {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hd : ∀ z : ℂ, 0 ≤ z.im → ‖χ z‖ ≤ C * (1 + ‖z‖) ^ (-α)) (x : ℝ) :
    ‖χ (x : ℂ)‖ ≤ C := by
  apply (hd x (by simp)).trans
  exact mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (norm_nonneg _)) (neg_nonpos.mpr hα.le))

/-! ## B. The two independent limits -/

/-- Shrinking the upper semicircle recovers π times the boundary value. -/
public lemma inner_arc (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im}) (ω : ℝ) :
    Tendsto (arc χ ω) (𝓝[>] 0) (𝓝 ((π : ℂ) * χ ω)) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr ?_
  intro δ hδ
  obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.mp
    (hc (x := (ω : ℂ)) (by simp)) (δ / 2 / π) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro r hr hdist
  have hr' : 0 < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr'] at hdist
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (arc_error hc ω hr'.le (χ ω) (δ := δ / 2 / π) ?_) ?_
  · intro θ hθ
    rw [← dist_eq_norm]
    apply le_of_lt
    apply h (arc_upper ω hr'.le hθ)
    simpa only [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hr', norm_exp_ofReal_mul_I, mul_one] using hdist
  · rw [div_mul_cancel₀ _ Real.pi_pos.ne']
    exact half_lt_self hδ

/-- The power law kills the outer arc, uniformly in the angle. -/
public lemma outer_arc (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im}) (ω : ℝ)
    {C α : ℝ} (hα : 0 < α) (hd : ∀ z : ℂ, 0 ≤ z.im → ‖χ z‖ ≤ C * (1 + ‖z‖) ^ (-α)) :
    Tendsto (arc χ ω) atTop (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => C * t ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  refine Metric.tendsto_atTop.mpr ?_
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow (δ / 2 / π) (by positivity)
  refine ⟨|ω| + |N|, ?_⟩
  intro r hr
  have hr' : 0 ≤ r := (add_nonneg (abs_nonneg ω) (abs_nonneg N)).trans hr
  rw [dist_eq_norm, ← mul_zero (π : ℂ)]
  refine lt_of_le_of_lt (arc_error hc ω hr' 0 (δ := δ / 2 / π) ?_) ?_
  · intro θ hθ
    rw [sub_zero]
    apply (hd _ (arc_upper ω hr' hθ)).trans
    apply le_of_lt
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [← Real.dist_0_eq_abs]
    apply hN
    have hnorm := norm_sub_le_norm_add ((r : ℂ) * exp (θ * I)) (ω : ℂ)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr', add_comm] at hnorm
    linarith [le_abs_self N]
  · rw [div_mul_cancel₀ _ Real.pi_pos.ne']
    exact half_lt_self hδ

end Electromagnetism.KramersKronig
