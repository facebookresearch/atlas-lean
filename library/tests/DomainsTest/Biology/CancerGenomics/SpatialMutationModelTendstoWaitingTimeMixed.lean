/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SpatialMutationModelTendstoWaitingTimeMixed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tests for the waiting time in the mixed regime

A concrete instance of `tendsto_waitingTime_mixed` in dimension `d = 1` with speed `α = 1` and
rates `μ_1 = μ_2 = 1`, `μ_i = N + 1` for `i ≥ 3`. Here `μ_1 ≫ α / N^2`, the largest nucleation
index is `l = 2`, and `μ_3 ≫ 1 / (α β_2^2)`, so for every model with these rates and every
`k ≥ 3`, `P(σ_k > β_2 t) → exp(-γ_1 t^3 / 6)`.
-/

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel
open WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

private def rates (N i : ℕ) : ℝ :=
  if i ≤ 2 then 1 else (N : ℝ) + 1

private def speed (_ : ℕ) : ℝ := 1

private theorem rates_pos (N i : ℕ) : 0 < rates N i := by
  unfold rates
  split <;> positivity

private theorem rates_increasing : AsympIncreasing rates := by
  intro i _
  refine ⟨1, ?_⟩
  change ∀ᶠ N : ℕ in atTop, rates N i / rates N (i + 1) ≤ 1
  refine Eventually.of_forall fun N => (div_le_iff₀ (rates_pos N _)).2 ?_
  rw [one_mul]
  by_cases hi : i + 1 ≤ 2
  · simp [rates, hi, show i ≤ 2 by omega]
  · by_cases hi' : i ≤ 2
    · simp [rates, hi, hi']
    · simp [rates, hi, hi']

private theorem rates_filling : MuchGreater (fun N => rates N 1) (fillingThreshold 1 speed) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hn
  exact hp.congr fun N => by norm_num [fillingThreshold, rates, speed, Real.rpow_two]

private theorem beta_two (N : ℕ) : beta 1 speed rates 2 N = (N : ℝ) ^ (-1 / 3 : ℝ) := by
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  norm_num [beta, speed, rates, h]

private theorem rate_ratio_three (N : ℕ) :
    rates N 3 / nucleationThreshold 1 speed rates 2 N =
      ((N : ℝ) + 1) / (N : ℝ) ^ (2 / 3 : ℝ) := by
  have hpow : ((N : ℝ) ^ (-(1 / 3) : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  unfold nucleationThreshold
  rw [beta_two]
  norm_num [rates, speed]
  rw [hpow, Real.rpow_neg (Nat.cast_nonneg _)]
  exact (div_eq_mul_inv _ _).symm

private theorem rates_later :
    MuchGreater (fun N => rates N 3) (nucleationThreshold 1 speed rates 2) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hN
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp hr) b] with N hN' hb
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN'
  rw [rate_ratio_three]
  apply hb.trans
  calc
    (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_sub hpos]
      norm_num
    _ ≤ _ := by
      rw [Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hpos.le _)

private theorem two_mem_nucleationSet : 2 ∈ nucleationSet 1 speed rates := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hN
  refine ⟨le_rfl, ?_⟩
  change Tendsto (fun N => rates N 2 / nucleationThreshold 1 speed rates 1 N) atTop (𝓝 0)
  have hb (N : ℕ) : beta 1 speed rates 1 N = (N : ℝ)⁻¹ := by
    norm_num [beta, rates, speed, Real.rpow_neg_one]
  refine (tendsto_inv_atTop_zero.comp hpow).congr fun N => ?_
  simp [nucleationThreshold, hb, speed, rates, inv_pow]

private theorem isGreatest_two : IsGreatest (nucleationSet 1 speed rates) 2 := by
  refine ⟨two_mem_nucleationSet, ?_⟩
  intro j hj
  by_contra! h
  have h3 := mem_nucleationSet_of_le (fun _ => one_pos) (fun N i _ => rates_pos N i)
    rates_increasing hj (by decide : 2 ≤ 3) (by omega : 3 ≤ j)
  have h3' : MuchLess (fun N => rates N 3) (nucleationThreshold 1 speed rates 2) := h3.2
  have := ge_of_tendsto (f := fun N => rates N 3 / nucleationThreshold 1 speed rates 2 N)
    h3' (tendsto_atTop.mp rates_later 1)
  norm_num at this

private theorem nucleationLimit_one_two (t : ℝ) :
    nucleationLimit 1 2 t = Real.exp (-(EuclideanLaplacian.unitBallVolume 1 / 6 * t ^ 3)) := by
  norm_num [nucleationLimit, Nat.factorial]

/-- The mixed-regime limit for the third type. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rates η) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta 1 speed rates 2 N * t < waitingTime speed η N 3 ω})
      atTop (𝓝 (Real.exp (-(EuclideanLaplacian.unitBallVolume 1 / 6 * t ^ 3)))) := by
  rw [← nucleationLimit_one_two]
  exact tendsto_waitingTime_mixed le_rfl (fun _ => one_pos) (fun N i _ => rates_pos N i) hM
    rates_increasing rates_filling isGreatest_two le_rfl (by decide) rates_later ht

/-- The same limit holds for every later type, here the fifth one at time `t = 1`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rates η) :
    Tendsto (fun N => P.real {ω | beta 1 speed rates 2 N < waitingTime speed η N 5 ω})
      atTop (𝓝 (Real.exp (-(EuclideanLaplacian.unitBallVolume 1 / 6)))) := by
  have h := tendsto_waitingTime_mixed (α := speed) (k := 5) le_rfl (fun _ => one_pos)
    (fun N i _ => rates_pos N i) hM rates_increasing rates_filling isGreatest_two le_rfl
    (by decide) rates_later one_pos
  rw [nucleationLimit_one_two, one_pow, mul_one] at h
  simp only [mul_one] at h
  exact h

/-- On the time scale `β_2 = N^{-1/3}`, the limit is a Weibull tail. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → ℕ → Ω → Measure (SpaceTime 1)} (hM : IsSpatialMutationModel P 1 rates η) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N : ℕ => P.real {ω | (N : ℝ) ^ (-1 / 3 : ℝ) * t < waitingTime speed η N 4 ω})
      atTop (𝓝 (Real.exp (-(EuclideanLaplacian.unitBallVolume 1 / 6 * t ^ 3)))) := by
  have h := tendsto_waitingTime_mixed (α := speed) (k := 4) le_rfl (fun _ => one_pos)
    (fun N i _ => rates_pos N i) hM rates_increasing rates_filling isGreatest_two le_rfl
    (by decide) rates_later ht
  rw [nucleationLimit_one_two] at h
  refine h.congr fun N => ?_
  rw [beta_two]
