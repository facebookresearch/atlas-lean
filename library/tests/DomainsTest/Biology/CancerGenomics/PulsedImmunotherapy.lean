/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PulsedImmunotherapy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tumour–immune model with pulsed CTL infusion: tests

With every rate and the dose equal to one and doses every `log 2`, the periodic CTL level falls from
`3` just after a dose to `2` just before the next one. The tumour-free subsystem has a solution from
every initial value, and the constant level `s / d₁` is not one, because it ignores the doses. The
periodic level also attracts the levels that start with no dose at time zero.
-/

namespace DomainsTest.Biology.CancerGenomics.PulsedImmunotherapy

open Domains.Biology.CancerGenomics.PulsedImmunotherapy Filter Set Topology

/-- Every rate and the dose equal to one, and the period `log 2`. -/
private noncomputable def ones : Params where
  s := 1
  ρ := 1
  α := 1
  c₁ := 1
  d₁ := 1
  r := 1
  b := 1
  c₂ := 1
  μ₁ := 1
  τ := Real.log 2
  s_pos := one_pos
  ρ_pos := one_pos
  α_pos := one_pos
  c₁_pos := one_pos
  d₁_pos := one_pos
  r_pos := one_pos
  b_pos := one_pos
  c₂_pos := one_pos
  μ₁_pos := one_pos
  τ_pos := Real.log_pos one_lt_two

private theorem exp_neg_log_two : Real.exp (-1 * Real.log 2) = 1 / 2 := by
  rw [neg_one_mul, Real.exp_neg, Real.exp_log two_pos, one_div]

-- Just after a dose the periodic level is `3`.
example : Tendsto ones.tumourFreeCTL (𝓝[>] 0) (𝓝 3) := by
  have h := ones.tumourFreeCTL_globally_attracting.2.1
  convert h using 2
  simp only [ones, exp_neg_log_two]
  norm_num

-- Just before the next dose it is `2`.
example : ones.tumourFreeCTL (Real.log 2) = 2 := by
  have h := ones.tumourFreeCTL_globally_attracting.1 0 (Real.log 2)
    (by simp [ones, Real.log_pos one_lt_two])
  rw [h]
  simp only [ones, Nat.cast_zero, zero_mul, sub_zero, exp_neg_log_two]
  norm_num

-- The tumour-free subsystem is the model without tumour cells.
example (p : Params) (x : ℝ → ℝ) : p.IsSolution x 0 ↔ p.IsTumourFreeSolution x where
  mp h :=
    ⟨fun n t ht => by simpa using h.hasDerivAt_ctl n t ht, h.tendsto_ctl, h.leftContinuous_ctl⟩
  mpr h :=
    { hasDerivAt_ctl := fun n t ht => by simpa using h.hasDerivAt n t ht
      hasDerivAt_tumour := fun n t _ => by simp
      tendsto_ctl := h.tendsto
      tendsto_tumour := fun _ => tendsto_const_nhds
      leftContinuous_ctl := h.leftContinuous
      leftContinuous_tumour := fun _ => continuousWithinAt_const }

-- The subsystem has a solution from every initial value.
example (p : Params) (x₀ : ℝ) : ∃ x, p.IsTumourFreeSolution x ∧ x 0 = x₀ := by
  have h := p.tumourFreeCTL_globally_attracting.2.2.2.2.1
  set c := x₀ - p.tumourFreeCTL 0
  have hc : Continuous fun t => c * Real.exp (-p.d₁ * t) := by fun_prop
  refine ⟨fun t => p.tumourFreeCTL t + c * Real.exp (-p.d₁ * t), ⟨fun n t ht => ?_, fun n => ?_,
    fun n => (h.leftContinuous n).add hc.continuousWithinAt⟩, by simp [c]⟩
  · have he : HasDerivAt (fun t => c * Real.exp (-p.d₁ * t))
        (c * (Real.exp (-p.d₁ * t) * (-p.d₁ * 1))) t :=
      ((hasDerivAt_id t).const_mul _).exp.const_mul c
    exact ((h.hasDerivAt n t ht).add he).congr_deriv (by ring)
  · convert (h.tendsto n).add ((hc.tendsto _).mono_left nhdsWithin_le_nhds) using 2
    ring

-- The equilibrium `s / d₁` of the equation between doses is not a solution: it ignores the doses.
example (p : Params) : ¬p.IsTumourFreeSolution fun _ => p.s / p.d₁ := fun h => by
  have := tendsto_nhds_unique (h.tendsto 0) tendsto_const_nhds
  linarith [p.μ₁_pos]

-- The periodic level also attracts the levels that start with no dose at time zero.
example (p : Params) (x : ℝ → ℝ)
    (hd : ∀ n : ℕ, ∀ t ∈ Ioo (n * p.τ) ((n + 1) * p.τ), HasDerivAt x (p.s - p.d₁ * x t) t)
    (h0 : Tendsto x (𝓝[>] 0) (𝓝 (x 0)))
    (hj : ∀ n : ℕ, n ≠ 0 → Tendsto x (𝓝[>] (n * p.τ)) (𝓝 (x (n * p.τ) + p.μ₁)))
    (hl : ∀ n : ℕ, ContinuousWithinAt x (Iic ((n + 1) * p.τ)) ((n + 1) * p.τ)) :
    Tendsto (fun t => x t - p.tumourFreeCTL t) atTop (𝓝 0) := by
  have hτ := p.τ_pos
  set z := Function.update x 0 (x 0 - p.μ₁)
  have hz {t : ℝ} (ht : 0 < t) : z =ᶠ[𝓝 t] x := by
    filter_upwards [lt_mem_nhds ht] with u hu using Function.update_of_ne hu.ne' _ _
  have h : p.IsTumourFreeSolution z := by
    refine ⟨fun n t ht => ?_, fun n => ?_, fun n => ?_⟩
    · have ht0 : 0 < t := (by positivity : (0 : ℝ) ≤ n * p.τ).trans_lt ht.1
      simpa only [(hz ht0).eq_of_nhds] using (hd n t ht).congr_of_eventuallyEq (hz ht0)
    · rcases eq_or_ne n 0 with rfl | hn
      · have : Tendsto z (𝓝[>] 0) (𝓝 (x 0)) := h0.congr' <| by
          filter_upwards [self_mem_nhdsWithin] with u hu using
            (Function.update_of_ne (ne_of_gt hu) _ _).symm
        simpa [z] using this
      · have ht0 : 0 < (n : ℝ) * p.τ := by positivity
        rw [(hz ht0).eq_of_nhds]
        exact (hj n hn).congr' ((hz ht0).filter_mono nhdsWithin_le_nhds).symm
    · have ht0 : 0 < ((n : ℝ) + 1) * p.τ := by positivity
      exact (hl n).congr_of_eventuallyEq ((hz ht0).filter_mono nhdsWithin_le_nhds)
        (hz ht0).eq_of_nhds
  refine (p.tumourFreeCTL_globally_attracting.2.2.2.2.2.1 z h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using by rw [(hz ht).eq_of_nhds]

end DomainsTest.Biology.CancerGenomics.PulsedImmunotherapy
