/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SpatialMutationDistanceMixed
import DomainsTest.Biology.CancerGenomics.SpatialMutationModel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the distance between first mutations in the mixed regime

In every dimension `d ≥ 1`, with speed `1` and the rates `μ_1 = μ_2 = 1` and
`μ_i = (N + 1)^{i - 2}` for `i ≥ 3`, the hypotheses on the rates hold and the largest nucleation
index is `2`. In dimension `2` this gives `κ_3 = (N + 1)^{-1/3}`, and for large `N` the first
mutations of types `2` and `3` are within this distance with probability more than `1/2`.
-/

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationDistanceMixed

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel
open WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

-- The subtraction is truncated, so the first two rates are `1`.
private noncomputable def rate (N i : ℕ) : ℝ := ((N : ℝ) + 1) ^ (i - 2)

private theorem rate_pos (N i : ℕ) : 0 < rate N i := pow_pos (by positivity) _

private theorem rate_increasing : AsympIncreasing rate := fun i _ =>
  isBoundedUnder_of ⟨1, fun N => div_le_one_of_le₀
    (pow_le_pow_right₀ (by simp) (by omega)) (rate_pos N (i + 1)).le⟩

private theorem rate_separated (i : ℕ) (hi : 3 ≤ i) :
    MuchLess (fun N => rate N i) (fun N => rate N (i + 1)) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr fun N => ?_
  have h : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, rate]
  rw [show i + 1 - 2 = i - 2 + 1 by omega, pow_succ]
  field_simp

private theorem rate_filling {d : ℕ} (hd : 1 ≤ d) :
    MuchGreater (fun N => rate N 1) (fillingThreshold d fun _ => 1) := by
  refine ((tendsto_rpow_atTop (y := ((d : ℝ) + 1) / d) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun N => ?_
  simp [rate, fillingThreshold]

private theorem two_mem_nucleationSet (d : ℕ) : 2 ∈ nucleationSet d (fun _ => 1) rate := by
  refine ⟨le_rfl, ?_⟩
  have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow (d + 1)
  rw [zero_pow d.succ_ne_zero] at h
  refine h.congr fun N => ?_
  simp [rate, nucleationThreshold, beta, Real.rpow_neg_one]

-- `μ_3 / (1 / β_2^{d+1}) = (N + 1) N^{-(d+1)/(d+2)} ≥ N^{1/(d+2)}`.
private theorem rate_three (d : ℕ) :
    MuchGreater (fun N => rate N 3) (nucleationThreshold d (fun _ => 1) rate 2) := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (y := 1 / ((d : ℝ) + 2))
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : beta d (fun _ => 1) rate 2 N = (N : ℝ) ^ (-1 / ((d : ℝ) + 2)) := by
    rw [beta, Finset.prod_Icc_succ_top (by norm_num)]
    simp [rate]
  have h2 : rate N 3 / nucleationThreshold d (fun _ => 1) rate 2 N =
      ((N : ℝ) + 1) * ((N : ℝ) ^ (-1 / ((d : ℝ) + 2))) ^ (d + 1) := by
    simp [rate, nucleationThreshold, h1]
  have h3 : 1 / ((d : ℝ) + 2) = 1 + -1 / ((d : ℝ) + 2) * ((d + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [h2, Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le, h3,
    Real.rpow_add hN', Real.rpow_one]
  gcongr
  linarith

private theorem isGreatest_two (d : ℕ) : IsGreatest (nucleationSet d (fun _ => 1) rate) 2 := by
  refine ⟨two_mem_nucleationSet d, fun i hi => ?_⟩
  by_contra h
  have h3 := (mem_nucleationSet_of_le (fun _ => one_pos) (fun N i _ => rate_pos N i)
    rate_increasing hi (i := 3) (by norm_num) (by omega)).2
  exact not_tendsto_atTop_of_tendsto_nhds h3 (rate_three d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem tendsto_distance {d : ℕ} (hd : 1 ≤ d) {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d rate η) {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance (fun _ => 1) η N j k ω /
      (1 * kappa d (fun _ => 1) rate (j + 1) N) ≤ s}) atTop (𝓝 (radiusCDF d s)) :=
  tendsto_firstMutationDistance_mixed hd (fun _ => one_pos) (fun N i _ => rate_pos N i) hM
    rate_increasing (rate_filling hd) (isGreatest_two d) le_rfl (rate_three d) rate_separated
    hj hjk hs

-- The limit does not depend on `k`, and `j` may exceed the nucleation index `2`.
example {η : ℕ → ℕ → Ω → Measure (SpaceTime 3)} (hM : IsSpatialMutationModel P 3 rate η) :
    Tendsto (fun N => P.real {ω | firstMutationDistance (fun _ => 1) η N 4 7 ω /
      (1 * kappa 3 (fun _ => 1) rate 5 N) ≤ 2}) atTop (𝓝 (radiusCDF 3 2)) :=
  tendsto_distance (by norm_num) hM (by norm_num) (by norm_num) two_pos

private theorem half_lt_radiusCDF : 1 / 2 < radiusCDF 2 1 := by
  rw [SpatialMutationModel.radiusCDF_eq 2 zero_le_one, SpatialMutationModel.unitBallVolume_two]
  have h1 : 0 ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(Real.pi * t ^ (2 + 1) / ((2 : ℕ) + 1))) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have h2 : Real.exp (-(Real.pi * 1 ^ (2 + 1) / ((2 : ℕ) + 1))) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    refine inv_strictAnti₀ two_pos ?_
    have h3 := Real.add_one_le_exp (Real.pi * 1 ^ (2 + 1) / ((2 : ℕ) + 1))
    have h4 := Real.pi_gt_three
    push_cast at h3 ⊢
    linarith
  have h3 := mul_nonneg (mul_nonneg Real.pi_pos.le (pow_nonneg zero_le_one 2)) h1
  linarith

example {η : ℕ → ℕ → Ω → Measure (SpaceTime 2)} (hM : IsSpatialMutationModel P 2 rate η) :
    ∀ᶠ N : ℕ in atTop, 1 / 2 < P.real {ω | firstMutationDistance (fun _ => 1) η N 2 3 ω ≤
      ((N : ℝ) + 1) ^ (-1 / 3 : ℝ)} := by
  filter_upwards [(tendsto_distance one_le_two hM le_rfl (Nat.lt_succ_self 2) one_pos).eventually
    (lt_mem_nhds half_lt_radiusCDF)] with N hN
  have h : kappa 2 (fun _ => 1) rate 3 N = ((N : ℝ) + 1) ^ (-1 / 3 : ℝ) := by
    simp only [kappa, rate, one_pow, mul_one]
    norm_num
  have hpos : 0 < ((N : ℝ) + 1) ^ (-1 / 3 : ℝ) := by positivity
  simpa only [h, one_mul, div_le_one hpos] using hN

end DomainsTest.Biology.CancerGenomics.SpatialMutationDistanceMixed
