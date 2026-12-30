/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.SIRIncidenceFit
import Domains.Biology.Epidemiology.SIRIncidenceFitCommonFinalSize
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Tests for the common final size of whole-line SIR epidemics

For `ρ = 2 log 2` a nontrivial whole-line epidemic is constructed for every infectious period,
with limiting susceptible fraction `1/2`. The theorem then gives this limit for every nontrivial
whole-line epidemic with this `ρ`. The disease-free solution has a different limit.
-/

open Filter Topology Set
open MathlibExt.Biology.Epidemiology.SIR.IncidenceFit MathlibExt.Analysis.ODE

namespace DomainsTest.Biology.Epidemiology.SIRIncidenceFitCommonFinalSize

/-- The reproduction number `2 log 2`, for which `1/2` solves the final-size equation. -/
private noncomputable def rho : ℝ := 2 * Real.log 2

private theorem rho_pos : 0 < rho := mul_pos two_pos (Real.log_pos one_lt_two)

/-- The conserved relation `log s + ρ (1 - s)`, which is `ρ I` along the epidemic. -/
private noncomputable def level (s : ℝ) : ℝ := Real.log s + rho * (1 - s)

private theorem level_half : level (1 / 2) = 0 := by
  simp only [level, rho, one_div, Real.log_inv]
  ring

private theorem level_one : level 1 = 0 := by simp [level]

/-- Strict concavity of the logarithm makes `level` positive between its zeros `1/2` and `1`. -/
private theorem level_pos {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : 0 < level s := by
  have h := strictConcaveOn_log_Ioi.2 (by simp : (1 / 2 : ℝ) ∈ Ioi 0)
    (by simp : (1 : ℝ) ∈ Ioi 0) (by norm_num) (by linarith [hs.2] : 0 < 2 * (1 - s))
    (by linarith [hs.1] : 0 < 2 * s - 1) (by ring)
  have he : 2 * (1 - s) * (1 / 2) + (2 * s - 1) * 1 = s := by ring
  simp only [smul_eq_mul] at h
  rw [he, one_div, Real.log_inv, Real.log_one] at h
  simp only [level, rho]
  linarith

/-- The scalar field `s ↦ -s (log s + ρ (1 - s)) / τ` of the susceptible fraction, frozen outside
`[1/2, 1]`. -/
private noncomputable def field (τ s : ℝ) : ℝ :=
  -(max (1 / 2) (min 1 s) / τ * level (max (1 / 2) (min 1 s)))

private theorem field_eq (τ : ℝ) {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    field τ s = -(s / τ * level s) := by
  simp only [field, min_eq_right hs.2, max_eq_right hs.1]

private theorem locallyLipschitz_field (τ : ℝ) : LocallyLipschitz (field τ) := by
  have hc : LipschitzWith 1 fun s : ℝ => max (1 / 2) (min 1 s) :=
    (LipschitzWith.id.const_min 1).const_max (1 / 2)
  intro s
  have hpos : max (1 / 2) (min 1 s) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2 : ℝ) (min 1 s))).ne'
  have hd : ContDiffAt ℝ 1 (fun y => -(y / τ * level y)) (max (1 / 2) (min 1 s)) := by
    unfold level
    have := Real.contDiffAt_log (n := 1).2 hpos
    fun_prop
  obtain ⟨K, t, ht, hK⟩ := hd.exists_lipschitzOnWith
  exact ⟨K * 1, _, hc.continuous.continuousAt ht, hK.comp hc.lipschitzOnWith (mapsTo_preimage _ _)⟩

private theorem exists_bound_field (τ : ℝ) : ∃ B, ∀ s, ‖field τ s‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (locallyLipschitz_field τ).continuous.continuousOn (s := Icc (1 / 2) 1)
  refine ⟨B, fun s => ?_⟩
  have hm : max (1 / 2) (min 1 s) ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h := hB _ hm
  rwa [field_eq τ hm] at h

private theorem field_neg {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : field τ s < 0 := by
  rw [field_eq τ (Ioo_subset_Icc_self hs), neg_lt_zero]
  exact mul_pos (div_pos (by linarith [hs.1]) hτ) (level_pos hs)

/-- For every infectious period `τ > 0` there is a nontrivial whole-line epidemic with
reproduction number `2 log 2`, `S 0 = 3/4` and final susceptible fraction `1/2`. -/
private theorem exists_epidemic {τ : ℝ} (hτ : 0 < τ) :
    ∃ S I : ℝ → ℝ, IsWholeLineEpidemic rho τ S I ∧ S 0 = 3 / 4 ∧
      Tendsto S atTop (𝓝 (1 / 2)) := by
  obtain ⟨B, hB⟩ := exists_bound_field τ
  obtain ⟨φ, h0, hd, -⟩ := ODE.exists_global_flow_of_bounded (locallyLipschitz_field τ) hB
  set S : ℝ → ℝ := fun t => φ t (3 / 4)
  have hS0 : S 0 = 3 / 4 := h0 _
  have hS (t : ℝ) : HasDerivAt S (field τ (S t)) t := hd _ t
  have hhalf : field τ (1 / 2) = 0 := by
    rw [field_eq τ (by norm_num), level_half, mul_zero, neg_zero]
  have hone : field τ 1 = 0 := by
    rw [field_eq τ (by norm_num), level_one, mul_zero, neg_zero]
  obtain ⟨-, hfwd, hlim⟩ := tendsto_of_forall_mem_Ioc_neg (a := 1 / 2) (locallyLipschitz_field τ)
    (fun t _ => (hS t).hasDerivWithinAt) (by rw [hS0]; norm_num) hhalf
    (fun y hy => field_neg hτ ⟨hy.1, hy.2.trans_lt (by rw [hS0]; norm_num)⟩)
  obtain ⟨-, hbwd, hlim'⟩ := tendsto_of_forall_mem_Ico_pos (a := 1) (F := fun y => -field τ y)
    (x := fun t => S (-t)) (LipschitzWith.id.neg.locallyLipschitz.comp (locallyLipschitz_field τ))
    (fun t _ => by
      have h := (hS (-t)).scomp t (hasDerivAt_neg t)
      exact (h.congr_deriv (by simp)).hasDerivWithinAt)
    (by rw [neg_zero, hS0]; norm_num) (by simp [hone])
    (fun y hy => neg_pos.2 (field_neg hτ
      ⟨lt_of_lt_of_le (by rw [neg_zero, hS0]; norm_num) hy.1, hy.2⟩))
  have hmem (t : ℝ) : S t ∈ Icc (1 / 2 : ℝ) 1 := by
    rcases le_total 0 t with ht | ht
    · exact ⟨(hfwd t ht).1, (hfwd t ht).2.trans (by rw [hS0]; norm_num)⟩
    · have := hbwd (-t) (neg_nonneg.2 ht)
      simp only [neg_neg, neg_zero, hS0] at this
      exact ⟨le_trans (by norm_num) this.1, this.2⟩
  have hpos (t : ℝ) : 0 < S t := lt_of_lt_of_le (by norm_num) (hmem t).1
  have hρ := rho_pos.ne'
  have hS' (t : ℝ) : HasDerivAt S (-(rho / τ * S t * (level (S t) / rho) / 1)) t :=
    (hS t).congr_deriv (by rw [field_eq τ (hmem t)]; field_simp)
  have hI' (t : ℝ) : HasDerivAt (fun s => level (S s) / rho)
      (rho / τ * S t * (level (S t) / rho) / 1 - 1 / τ * (level (S t) / rho)) t := by
    have hne := (hpos t).ne'
    refine ((((hS' t).log hne).add (((hS' t).const_sub 1).const_mul rho)).div_const
      rho).congr_deriv ?_
    field_simp
    ring
  refine ⟨S, fun t => level (S t) / rho, ⟨hτ, ⟨0, ?_⟩, ?_, fun b => ⟨?_, ?_, ?_⟩⟩, hS0, hlim⟩
  · exact (div_pos (level_pos (by rw [hS0]; norm_num)) rho_pos).ne'
  · simpa [Function.comp_def] using hlim'.comp tendsto_neg_atBot_atTop
  · exact fun t _ => (hS' (t + b)).comp_add_const t b
  · exact fun t _ => (hI' (t + b)).comp_add_const t b
  · intro t _
    refine ((((hS' (t + b)).comp_add_const t b).const_sub 1).sub
      ((hI' (t + b)).comp_add_const t b)).congr_deriv ?_
    ring

/-- Epidemics with periods `1` and `3` exist, and share the final susceptible fraction `1/2`. -/
example : ∃ S₁ I₁ S₂ I₂ : ℝ → ℝ, IsWholeLineEpidemic rho 1 S₁ I₁ ∧
    IsWholeLineEpidemic rho 3 S₂ I₂ ∧ Tendsto S₁ atTop (𝓝 (1 / 2)) ∧
    Tendsto S₂ atTop (𝓝 (1 / 2)) := by
  obtain ⟨S₁, I₁, h₁, -, hq⟩ := exists_epidemic one_pos
  obtain ⟨S₂, I₂, h₂, -⟩ := exists_epidemic three_pos
  obtain ⟨q, hq₁, hq₂⟩ := commonFinalSize h₁ h₂
  exact ⟨S₁, I₁, S₂, I₂, h₁, h₂, hq, tendsto_nhds_unique hq₁ hq ▸ hq₂⟩

/-- Every nontrivial whole-line epidemic with reproduction number `2 log 2`, whatever its
infectious period, has limiting susceptible fraction `1/2`. -/
private theorem tendsto_half {τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic rho τ S I) :
    Tendsto S atTop (𝓝 (1 / 2)) := by
  obtain ⟨S₁, I₁, h₁, -, hq⟩ := exists_epidemic one_pos
  obtain ⟨q, hq₁, hq₂⟩ := commonFinalSize h₁ h
  exact tendsto_nhds_unique hq₁ hq ▸ hq₂

/-- Its final size is `1/2` as well. -/
example {τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic rho τ S I) :
    Tendsto (fun t => 1 - S t) atTop (𝓝 (1 / 2)) := by
  convert (tendsto_half h).const_sub 1 using 2
  norm_num

/-- The nontriviality hypothesis matters: the disease-free solution `S = 1`, `I = 0` meets all the
other conditions for `ρ = 2 log 2`, but shares its limit with no nontrivial epidemic. -/
example {τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic rho τ S I) :
    (∀ b : ℝ, MathlibExt.Biology.Epidemiology.SIR.IsSolution (rho / τ) (1 / τ) 1
      (fun t => (fun _ => 1 : ℝ → ℝ) (t + b)) (fun t => (fun _ => 0 : ℝ → ℝ) (t + b))
      (fun _ => 1 - 1 - 0)) ∧
    ¬ ∃ q : ℝ, Tendsto S atTop (𝓝 q) ∧ Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 q) := by
  refine ⟨fun b => ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩, ?_⟩
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (1 - 1 - 0 : ℝ)
  · rintro ⟨q, hq, hq'⟩
    have h1 := tendsto_nhds_unique hq (tendsto_half h)
    have h2 := tendsto_nhds_unique hq' tendsto_const_nhds
    norm_num [h1] at h2

end DomainsTest.Biology.Epidemiology.SIRIncidenceFitCommonFinalSize
