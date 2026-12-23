/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SpatialMutationModelTendstoFirstMutationDistanceFast

/-!
# Tests for the distance between first mutations when later mutations are fast

On the circle (`d = 1`) with speed `α = 1`, the rates `μ_i = (N + 1)^{3 (i - 1)}`, that is
`1, (N + 1)^3, (N + 1)^6, …`, satisfy every condition on the rates, so the law of `D_{j,k}` holds
for every model with these rates and all `1 ≤ j < k`. In particular `D_{1,2}` and `D_{1,3}` have
the same limit law on the scale `κ_2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel
open WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationModelTendstoFirstMutationDistanceFast

noncomputable def rate (N i : ℕ) : ℝ := ((N : ℝ) + 1) ^ (3 * (i - 1))

theorem rate_pos (N i : ℕ) : 0 < rate N i := by
  unfold rate
  positivity

theorem rate_one (N : ℕ) : rate N 1 = 1 := by simp [rate]

theorem rate_two (N : ℕ) : rate N 2 = ((N : ℝ) + 1) ^ 3 := by simp [rate]

theorem muchLess_rate {i : ℕ} (hi : 1 ≤ i) :
    MuchLess (fun N => rate N i) fun N => rate N (i + 1) := by
  have h1 : Tendsto (fun N : ℕ => (((N : ℝ) + 1) ^ 3)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  refine h1.congr fun N => ?_
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have h2 : ((N : ℝ) + 1) ^ (3 * n) ≠ 0 := by positivity
  simp only [rate, Nat.add_sub_cancel, mul_add, mul_one, pow_add]
  field_simp

theorem tendsto_distance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rate η) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance (fun _ => 1) η N j k ω /
      (1 * kappa 1 (fun _ => 1) rate (j + 1) N) ≤ s}) atTop (𝓝 (radiusCDF 1 s)) := by
  refine tendsto_firstMutationDistance_fast le_rfl (fun _ => one_pos) (fun N i _ => rate_pos N i) hM
    (fun i hi => (muchLess_rate hi).isBoundedUnder_le) (fun i hi => muchLess_rate (by omega))
    ?_ ?_ hj hjk hs
  · -- `μ_1 / (α / N^2) = N^2`
    refine ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_natCast_atTop_atTop).congr
      fun N => ?_
    simp only [Function.comp_apply, rate_one, fillingThreshold]
    norm_num
  · -- `μ_2 / (N μ_1)^2 = (N + 1)^3 / N^2 ≥ N`
    refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [rate_one, rate_two, sweepThreshold]
    rw [le_div_iff₀ (by positivity)]
    norm_num
    nlinarith

-- The limit law of the distance does not depend on the later type.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rate η) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (fun N =>
      P.real {ω | firstMutationDistance (fun _ => 1) η N 1 2 ω /
        (1 * kappa 1 (fun _ => 1) rate 2 N) ≤ s} -
      P.real {ω | firstMutationDistance (fun _ => 1) η N 1 3 ω /
        (1 * kappa 1 (fun _ => 1) rate 2 N) ≤ s}) atTop (𝓝 0) := by
  simpa using (tendsto_distance hM le_rfl (by norm_num : 1 < 2) hs).sub
    (tendsto_distance hM le_rfl (by norm_num : 1 < 3) hs)

end DomainsTest.Biology.CancerGenomics.SpatialMutationModelTendstoFirstMutationDistanceFast
