/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellSlowManifold
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-! Tests for the cancer stem cell slow manifold with the linear volume limitation
`F(n) = (1 - n)⁺`: exact values of `v*_α`, `v_α(u)`, `f(u)` and of the minimal speed `σ*(α)` in the
regimes `α < 1`, `α = 1` and `α > 1`, instances of the general theorems, and concrete invasion data
and solutions of the reduced equation (`IsInvasionData`, `IsReducedSolution`). -/

@[expose] public section

open Set Domains.Biology.CancerGenomics.StemCellSlowManifold

namespace DomainsTest.Biology.CancerGenomics.StemCellSlowManifold

/-! The linear volume limitation is a `VolumeLimitation` (non-vacuity). -/

example : VolumeLimitation.linear 0 = 1 ∧ VolumeLimitation.linear (1 / 4) = 3 / 4 ∧
    VolumeLimitation.linear 2 = 0 := by
  refine ⟨VolumeLimitation.linear.map_zero, ?_,
    VolumeLimitation.linear.eq_zero_of_one_le 2 (by norm_num)⟩
  change max (1 - 1 / 4 : ℝ) 0 = 3 / 4
  norm_num

/-! Starting values `v*_α`: `1 - α` for `α < 1` and `0` for `α ≥ 1`. -/

example : vStar VolumeLimitation.linear (1 / 2) = 1 / 2 := by
  rw [(linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).1]
  norm_num

example : vStar VolumeLimitation.linear 1 = 0 := by
  rw [(linear_slowManifold (by norm_num : (0 : ℝ) < 1)).1]
  norm_num

example : vStar VolumeLimitation.linear 2 = 0 := by
  rw [(linear_slowManifold (by norm_num : (0 : ℝ) < 2)).1]
  norm_num

example : VolumeLimitation.linear (vStar VolumeLimitation.linear (1 / 4)) = 1 / 4 := by
  rw [(vStar_spec VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 4)).2.2]
  norm_num

/-! Exact values of the graph `v_α(u)` in the three regimes. -/

example : slowManifoldGraph VolumeLimitation.linear (1 / 2) (3 / 8) = 3 / 8 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).2 (3 / 8)
      ⟨by norm_num, by norm_num⟩).1,
    show (1 - 1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) * (3 / 8) = 1 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : slowManifoldGraph VolumeLimitation.linear (1 / 2) 0 = 1 / 2 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).2 0 ⟨le_rfl, by norm_num⟩).1,
    show (1 - 1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) * 0 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : slowManifoldGraph VolumeLimitation.linear (1 / 2) 1 = 0 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).2 1 ⟨by norm_num, le_rfl⟩).1,
    show (1 - 1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) * 1 = (3 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : slowManifoldGraph VolumeLimitation.linear 1 (1 / 4) = 1 / 4 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 1)).2 (1 / 4)
      ⟨by norm_num, by norm_num⟩).1,
    show (1 - 1 : ℝ) ^ 2 + 4 * 1 * (1 / 4) = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : slowManifoldGraph VolumeLimitation.linear 2 (3 / 8) = 1 / 8 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 2)).2 (3 / 8)
      ⟨by norm_num, by norm_num⟩).1,
    show (1 - 2 : ℝ) ^ 2 + 4 * 2 * (3 / 8) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : slowManifoldGraph VolumeLimitation.linear 2 0 = 0 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 2)).2 0 ⟨le_rfl, by norm_num⟩).1,
    show (1 - 2 : ℝ) ^ 2 + 4 * 2 * 0 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! Exact values of the reduced reaction term `f(u) = F(u + v_α(u)) u`. -/

example : reaction VolumeLimitation.linear (1 / 2) (3 / 8) = 3 / 32 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).2 (3 / 8)
      ⟨by norm_num, by norm_num⟩).2,
    show (1 - 1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) * (3 / 8) = 1 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : reaction VolumeLimitation.linear 2 (3 / 8) = 3 / 16 := by
  rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 2)).2 (3 / 8)
      ⟨by norm_num, by norm_num⟩).2,
    show (1 - 2 : ℝ) ^ 2 + 4 * 2 * (3 / 8) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! Points on and off the slow manifold. -/

example : ((3 / 8 : ℝ), (3 / 8 : ℝ)) ∈ slowManifold VolumeLimitation.linear (1 / 2) := by
  change (1 / 2 : ℝ) * (3 / 8) = max (1 - (3 / 8 + 3 / 8)) 0 * (3 / 8 + 3 / 8)
  norm_num

example : ((0 : ℝ), (1 / 2 : ℝ)) ∈ slowManifold VolumeLimitation.linear (1 / 2) ∧
    ((0 : ℝ), (0 : ℝ)) ∈ slowManifold VolumeLimitation.linear (1 / 2) ∧
    ((0 : ℝ), (1 / 4 : ℝ)) ∉ slowManifold VolumeLimitation.linear (1 / 2) := by
  have hv : vStar VolumeLimitation.linear (1 / 2) = 1 / 2 := by
    rw [(linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).1]
    norm_num
  have h := fun v (hv0 : (0 : ℝ) ≤ v) ↦
    mem_slowManifold_zero_iff VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 2) hv0
  refine ⟨(h _ (by norm_num)).2 (Or.inr hv.symm), (h _ le_rfl).2 (Or.inl rfl), fun hm ↦ ?_⟩
  rcases (h _ (by norm_num)).1 hm with h0 | h0
  · norm_num at h0
  · rw [hv] at h0
    norm_num at h0

/-! Instances of the general theorems. -/

example : slowManifoldGraph VolumeLimitation.linear 2 (3 / 8) <
    slowManifoldGraph VolumeLimitation.linear (1 / 2) (3 / 8) :=
  slowManifoldGraph_lt_of_lt VolumeLimitation.linear (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩

example : HasDerivWithinAt (slowManifoldGraph VolumeLimitation.linear 2) 1 (Icc 0 1) 0 := by
  have h := (slowManifoldGraph_slope_zero VolumeLimitation.linear (by norm_num : (0 : ℝ) < 2)).2.1
    (by norm_num)
  norm_num at h
  exact h

example : ¬ DifferentiableWithinAt ℝ (slowManifoldGraph VolumeLimitation.linear 1) (Icc 0 1) 0 :=
  (slowManifoldGraph_slope_zero VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1)).2.2 rfl

example : HasDerivWithinAt (reaction VolumeLimitation.linear (1 / 2)) (1 / 2) (Icc 0 1) 0 := by
  have h := (reaction_fisherKPP VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2.1
  rwa [(vStar_spec VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 2)).2.2,
    min_eq_left (by norm_num)] at h

example : reaction VolumeLimitation.linear (1 / 2) (3 / 8) ≤ 1 / 2 * (3 / 8) := by
  have h := reaction_le_mul VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 2)
    (u := 3 / 8) ⟨by norm_num, by norm_num⟩
  rwa [(vStar_spec VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 2)).2.2,
    min_eq_left (by norm_num)] at h

/-! Minimal invasion speeds `σ*(α) = 2 √(d min(α, 1))` in both regimes. -/

example : invasionSpeed 1 (1 / 4) = 1 := by
  rw [invasionSpeed, min_eq_left (by norm_num), show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : invasionSpeed 1 1 = 2 ∧ invasionSpeed 1 4 = 2 := by
  refine ⟨?_, ?_⟩ <;> rw [invasionSpeed, min_eq_right (by norm_num)] <;> norm_num

example : invasionSpeed 4 (1 / 4) = 2 ∧ invasionSpeed 4 2 = 4 := by
  refine ⟨?_, ?_⟩
  · rw [invasionSpeed, min_eq_left (by norm_num)]
    norm_num
  · rw [invasionSpeed, min_eq_right (by norm_num), show (4 : ℝ) * 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

example : invasionSpeed 1 (1 / 4) < invasionSpeed 1 4 :=
  (invasionSpeed_paradox (by norm_num : (0 : ℝ) < 1)).2.2.1 (1 / 4) ⟨by norm_num, by norm_num⟩ 4
    (by norm_num)

example : invasionSpeed 1 (1 / 4) = 2 * √(1 * VolumeLimitation.linear
    (vStar VolumeLimitation.linear (1 / 4))) :=
  (invasionSpeed_eq VolumeLimitation.linear (by norm_num) (by norm_num)).1

example : (1 : ℝ) ∈ {σ : ℝ | ∃ μ > 0, 1 * μ ^ 2 - σ * μ + 1 / 4 = 0} ∧
    (9 / 10 : ℝ) ∉ {σ : ℝ | ∃ μ > 0, 1 * μ ^ 2 - σ * μ + 1 / 4 = 0} := by
  have h := isLeast_linearSpreadingSpeed (d := 1) (r := 1 / 4) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, fun hm ↦ ?_⟩
  have := h.2 hm
  norm_num at this

example (φ : ℝ → ℝ) : ¬ IsTravellingFront VolumeLimitation.linear (1 / 4) 1 (1 / 2) φ := by
  refine (not_isTravellingFront_of_sq_lt VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1)).1 ?_
  rw [(vStar_spec VolumeLimitation.linear (by norm_num : (0 : ℝ) < 1 / 4)).2.2,
    min_eq_left (by norm_num)]
  norm_num

/-! The stem-cell density and the total density at the point `(3 / 8, 3 / 8)` of the slow manifold
for `α = 1 / 2`. -/

example : stemDensity VolumeLimitation.linear (1 / 2) (3 / 4) = 3 / 8 := by
  change (3 / 4 : ℝ) - max (1 - 3 / 4) 0 * (3 / 4) / (1 / 2) = 3 / 8
  norm_num

example : totalDensity VolumeLimitation.linear (1 / 2) (3 / 8) = 3 / 4 := by
  have h : slowManifoldGraph VolumeLimitation.linear (1 / 2) (3 / 8) = 3 / 8 := by
    rw [((linear_slowManifold (by norm_num : (0 : ℝ) < 1 / 2)).2 (3 / 8)
        ⟨by norm_num, by norm_num⟩).1,
      show (1 - 1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) * (3 / 8) = 1 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [slowManifoldGraph] at h
  rw [eq_add_of_sub_eq h]
  norm_num

/-! Invasion initial data and solutions of the reduced equation (non-vacuity): the clamped ramp
`u₀(x) = max(0, min(1, -x))` is invasion data, and the constant states `u = 0` and, for `α > 0`,
`u = 1` are solutions. -/

example : IsInvasionData (fun x ↦ max 0 (min 1 (-x))) := by
  unfold IsInvasionData
  refine ⟨continuous_const.max (continuous_const.min continuous_neg), fun a b hab ↦ ?_,
    fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, 0, fun x hx ↦ ?_⟩
  · exact max_le_max le_rfl (min_le_min le_rfl (neg_le_neg hab))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (-1)] with x hx
    rw [min_eq_left (le_neg.mpr hx), max_eq_right zero_le_one]
  · change max 0 (min 1 (-x)) = 0
    rw [min_eq_right ((neg_nonpos.mpr hx.le).trans zero_le_one), max_eq_left (neg_nonpos.mpr hx.le)]

example (F : VolumeLimitation) (α d : ℝ) : IsReducedSolution F α d (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  unfold IsReducedSolution
  refine ⟨continuousOn_const, fun _ ↦ rfl, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun τ _ ↦
    ⟨contDiff_const, fun x ↦ ?_⟩⟩
  simpa [reaction] using hasDerivAt_const τ (0 : ℝ)

example (F : VolumeLimitation) {α : ℝ} (hα : 0 < α) (d : ℝ) :
    IsReducedSolution F α d (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  unfold IsReducedSolution
  refine ⟨continuousOn_const, fun _ ↦ rfl, fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun τ _ ↦
    ⟨contDiff_const, fun x ↦ ?_⟩⟩
  have h1 : reaction F α 1 = 0 := (reaction_fisherKPP F hα).2.1
  simpa [h1] using hasDerivAt_const τ (1 : ℝ)

end DomainsTest.Biology.CancerGenomics.StemCellSlowManifold
