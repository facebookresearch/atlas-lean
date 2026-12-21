/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.MacroscopicCircadianClock
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Biology.Physiology.MacroscopicCircadianClock

open Domains.Biology.Physiology.MacroscopicCircadianClock
open MeasureTheory Set

private def testParams : Params where
  α₀ := 2
  δ := 1
  G := 3
  I₀ := 1
  p := 1
  D := 0
  γ := 15
  K := 32
  β := 0
  ω₀ := 0
  σ := 1
  A₁ := 1
  A₂ := 1
  βL₁ := 0
  βL₂ := 0
  alpha0_pos := by norm_num
  delta_pos := by norm_num
  gain_pos := by norm_num
  intensity_pos := by norm_num
  exponent_pos := by norm_num
  noise_nonneg := by norm_num
  width_pos := by norm_num

example : lightActivation testParams 0 = 0 := by
  norm_num [lightActivation, testParams, Real.rpow_one]

example : lightActivation testParams 1 = 1 := by
  norm_num [lightActivation, testParams, Real.rpow_one]

example : processedLight testParams 1 (1 / 2) = 3 / 2 := by
  norm_num [processedLight, lightActivation, testParams, Real.rpow_one]

example : firstOrderParameter (1 / 2) 0 = (1 / 2 : ℂ) := by
  simp [firstOrderParameter]

-- In darkness, coupling cancels amplitude damping, giving a genuine solution
-- on the entire real line. The interval is maximal regardless of behavior off it.
private theorem darkEquilibrium : IsMacroscopicClock testParams (fun _ => 0) Set.univ
    (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, ⟨⟨0, Set.mem_univ _⟩, Set.ordConnected_univ, ?_, ?_⟩, ?_⟩
  · intro t _
    norm_num [Set.mem_Ioc]
  · intro s _ t _
    norm_num [testParams, lightActivation, processedLight, Real.rpow_one, intervalIntegrable_const]
  · intro I _ _ _ hIJ _ _ _ _
    exact Set.Subset.antisymm (Set.subset_univ I) hIJ

example (J : Set ℝ) (n ψ : ℝ → ℝ) :
    ¬ IsMacroscopicClock testParams (fun _ => 0) J n (fun _ => 0) ψ := by
  intro h
  obtain ⟨t, ht⟩ := h.2.1.1
  exact (lt_irrefl (0 : ℝ)) (h.2.1.2.2.1 t ht).1

example : ¬ IsMacroscopicClock testParams (fun _ => 0) (Set.Icc 0 1)
    (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0) := by
  intro h
  have extended := h.2.2 Set.univ (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0)
    (Set.subset_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hEq := extended darkEquilibrium.2.1
  have hTwo : (2 : ℝ) ∈ Set.Icc 0 1 := hEq ▸ Set.mem_univ 2
  norm_num at hTwo

private noncomputable def stepLight (t : ℝ) : ℝ := if t < 0 then 0 else 1

private noncomputable def dayN (t : ℝ) : ℝ := (1 - Real.exp (-120 * t)) / 2

private noncomputable def dayRate (t : ℝ) : ℝ := 60 * Real.exp (-120 * t)

private noncomputable def stepN (t : ℝ) : ℝ := if t < 0 then 0 else dayN t

private noncomputable def stepRate (t : ℝ) : ℝ := if t < 0 then 0 else dayRate t

private theorem dayN_hasDerivAt (t : ℝ) : HasDerivAt dayN (dayRate t) t := by
  have h := (((hasDerivAt_id t).const_mul (-120 : ℝ)).exp.const_sub (1 : ℝ)).div_const 2
  convert h using 1
  · rfl
  · simp only [dayRate, id_eq, mul_one]
    ring

private theorem stepRate_from_zero (t : ℝ) :
    IntervalIntegrable stepRate volume 0 t ∧ (∫ s in 0..t, stepRate s) = stepN t := by
  by_cases ht : t < 0
  · have hEq : EqOn (fun _ : ℝ => (0 : ℝ)) stepRate (uIoo 0 t) := by
      rw [uIoo_of_ge ht.le]
      intro s hs
      simp [stepRate, hs.2]
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo hEq, ?_⟩
    rw [← intervalIntegral.integral_congr_uIoo hEq]
    simp [stepN, ht]
  · have hEq : EqOn dayRate stepRate (uIoo 0 t) := by
      rw [uIoo_of_le (le_of_not_gt ht)]
      intro s hs
      simp [stepRate, hs.1.not_gt]
    have hc : Continuous dayRate := by
      unfold dayRate
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hInt := hc.intervalIntegrable (μ := volume) 0 t
    refine ⟨hInt.congr_uIoo hEq, ?_⟩
    rw [← intervalIntegral.integral_congr_uIoo hEq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dayN_hasDerivAt s) hInt]
    simp [stepN, ht, dayN]

private theorem stepN_integral (s t : ℝ) :
    IntervalIntegrable stepRate volume s t ∧ (∫ u in s..t, stepRate u) = stepN t - stepN s := by
  obtain ⟨hs, hns⟩ := stepRate_from_zero s
  obtain ⟨ht, hnt⟩ := stepRate_from_zero t
  have hst := hs.symm.trans ht
  refine ⟨hst, ?_⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals hs hst]

private def switchParams : Params := { testParams with σ := 0, A₁ := 0, A₂ := 0 }

private theorem stepRate_eq :
    (fun t => 60 * (lightActivation switchParams (stepLight t) * (1 - stepN t) -
      switchParams.δ * stepN t)) = stepRate := by
  funext t
  by_cases ht : t < 0
  · norm_num [switchParams, testParams, lightActivation, Real.rpow_one, stepLight, stepN,
      stepRate, ht]
  · norm_num [switchParams, testParams, lightActivation, Real.rpow_one, stepLight, stepN,
      stepRate, dayN, dayRate, ht]
    ring

-- The light-processing state is zero at the switch and then responds to light.
-- Only the amplitude and phase light couplings are zero in this example.
example : IsMacroscopicClock switchParams stepLight Set.univ stepN (fun _ => 1 / 2)
    (fun _ => 0) ∧ stepN 0 = 0 ∧ 0 < stepN 1 := by
  refine ⟨?_, by simp [stepN, dayN], ?_⟩
  · refine ⟨fun t => by unfold stepLight; split_ifs <;> norm_num,
      ⟨⟨0, Set.mem_univ _⟩, Set.ordConnected_univ, ?_, ?_⟩, ?_⟩
    · intro t _
      norm_num [Set.mem_Ioc]
    · intro s _ t _
      dsimp only
      rw [stepRate_eq]
      obtain ⟨hInt, hEq⟩ := stepN_integral s t
      norm_num [switchParams, testParams, intervalIntegrable_const, hInt, hEq]
    · intro I _ _ _ hIJ _ _ _ _
      exact Set.Subset.antisymm (Set.subset_univ I) hIJ
  · rw [stepN, ite_eq_right (by norm_num : ¬ (1 : ℝ) < 0), dayN]
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num)

end DomainsTest.Biology.Physiology.MacroscopicCircadianClock
