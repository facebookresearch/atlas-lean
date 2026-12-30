/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SpatialMutationModelTendstoWaitingTimeNucleation

/-!
# Tests for the waiting time in the nucleation regime

Concrete parameters on the circle of length `N`: speed `1` and the rate `1 / (N + 1)` for every
mutation type satisfy the hypotheses for `k = 2`, and the limit of `P(σ_2 > β_2 t)` is
`exp (-t ^ 3 / 3)`.
-/

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel
open EuclideanLaplacian (unitBallVolume)
open WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationModelTendstoWaitingTimeNucleation

/-- The rate `1 / (N + 1)` for every mutation type. -/
noncomputable def rate (N _i : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem rate_pos (N i : ℕ) : 0 < rate N i := by
  unfold rate
  positivity

theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have h : Real.Gamma (1 / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [unitBallVolume, measureReal_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_one, h, ENNReal.ofReal_one, one_mul, pow_one]
  rw [show √Real.pi / (√Real.pi / 2) = 2 by field_simp]
  simp

theorem nucleationLimit_one_two (t : ℝ) : nucleationLimit 1 2 t = Real.exp (-t ^ 3 / 3) := by
  rw [nucleationLimit, unitBallVolume_one]
  congr 1
  norm_num [Nat.factorial]
  ring

theorem asympIncreasing_rate : AsympIncreasing rate := fun i _ =>
  isBoundedUnder_of ⟨1, fun N => (div_self (rate_pos N i).ne').le⟩

theorem muchGreater_rate :
    MuchGreater (fun N => rate N 1) (fillingThreshold 1 fun _ => 1) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ ((((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) = N ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [fillingThreshold, h2, rate, div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul,
    div_le_div_iff₀ two_pos (by positivity)]
  nlinarith

theorem beta_rate {N : ℕ} (hN : 1 ≤ N) : beta 1 (fun _ => 1) rate 1 N = ((N : ℝ) + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [beta]
  norm_num [rate]
  rw [Real.rpow_neg_one]
  field_simp

theorem muchLess_rate :
    MuchLess (fun N => rate N 2) (nucleationThreshold 1 (fun _ => 1) rate (2 - 1)) := by
  have h : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ N : ℕ in atTop, rate N 2 / nucleationThreshold 1 (fun _ => 1) rate (2 - 1) N =
      ((N : ℝ) + 1) / N ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [nucleationThreshold, show 2 - 1 = 1 from rfl, beta_rate hN, rate, one_pow, one_mul,
      one_add_one_eq_two, div_pow]
    field_simp
  refine squeeze_zero' (h2.mono fun N hN => ?_) ?_ h
  · rw [hN]
    positivity
  · filter_upwards [h2, eventually_ge_atTop 1] with N h3 hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [h3, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- For speed `1` and all rates `1 / (N + 1)` on the circle, `P(σ_2 > β_2 t) → exp (-t ^ 3 / 3)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rate η) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta 1 (fun _ => 1) rate 2 N * t <
      waitingTime (fun _ => 1) η N 2 ω}) atTop (𝓝 (Real.exp (-t ^ 3 / 3))) := by
  rw [← nucleationLimit_one_two]
  exact tendsto_waitingTime_nucleation le_rfl (fun _ => one_pos) (fun N i _ => rate_pos N i) hM
    asympIncreasing_rate le_rfl muchGreater_rate muchLess_rate ht

end DomainsTest.Biology.CancerGenomics.SpatialMutationModelTendstoWaitingTimeNucleation
