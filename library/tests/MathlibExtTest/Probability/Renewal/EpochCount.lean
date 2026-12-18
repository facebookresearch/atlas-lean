/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Renewal.EpochCount
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! # The number of renewals at time zero for gaps with an atom at zero -/

open ProbabilityTheory MeasureTheory Set Filter
open MathlibExt.Probability.RenewalProcessesWanted
open scoped NNReal ENNReal

-- The distinguished initial epoch never contributes. To count k renewals by time zero,
-- precisely the first k nonnegative gaps must all vanish; later gaps are unrestricted.
private lemma count_zero_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : RenewalProcess P) (k : ℕ) :
    P {ω | k ≤ PoissonProcess.count p.gap 0 ω} = P {ω | p.gap 0 ω = 0} ^ k := by
  let B := fun i : ℕ ↦ p.gap i ⁻¹' ({0} : Set ℝ)
  have he : {ω | k ≤ PoissonProcess.count p.gap 0 ω} =ᵐ[P] ⋂ i ∈ Finset.range k, B i := by
    filter_upwards [(renewalProcess_specification p).2.1] with ω hω
    rw [← (hω.2 0).2.2.1 k]; simp only [NNReal.coe_zero, PoissonProcess.arrivalTime, mem_iInter,
      B, mem_preimage, mem_singleton_iff]
    rw [← Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ p.gap_nonneg i ω)]
    exact ⟨fun h ↦ le_antisymm h (Finset.sum_nonneg fun i _ ↦ p.gap_nonneg i ω), Eq.le⟩
  have hB (i : ℕ) : P (B i) = P {ω | p.gap 0 ω = 0} :=
    (p.identDistrib_gap i).measure_mem_eq (measurableSet_singleton 0)
  rw [measure_congr he, p.indep_gap.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ ↦ {0}) (fun _ _ ↦ measurableSet_singleton _)]
  change (∏ i ∈ Finset.range k, P (B i)) = _
  simp [hB]

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
local notation "ν" => bernoulliMeasure (0 : ℝ≥0) 1 half
local notation "P" => Measure.infinitePi (fun _ : ℕ ↦ ν)

private lemma coord (i : ℕ) : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω i) ν P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw

private noncomputable def process : RenewalProcess P where
  gap i ω := ω i
  measurable_gap i := NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)
  gap_nonneg _ _ := NNReal.coe_nonneg _
  indep_gap := iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ≥0) ↦ (x : ℝ))
    (fun _ ↦ NNReal.continuous_coe.measurable)
  identDistrib_gap i := ((coord i).identDistrib (coord 0)).comp NNReal.continuous_coe.measurable
  measure_gap_pos := by
    change 0 < P {ω | 0 < ω 0}
    rw [(coord 0).measure_eq (p := fun x ↦ 0 < x) measurableSet_Ioi]
    change 0 < ν (Ioi 0)
    rw [bernoulliMeasure_apply_of_notMem_of_mem half measurableSet_Ioi (by simp) (by norm_num)]
    rw [ENNReal.coe_nnreal_eq]; change 0 < ENNReal.ofReal (1 - 1 / 2); positivity

-- Tied epochs are not merged: even three renewals at or before time zero have positive probability.
example : P {ω | 3 ≤ PoissonProcess.count process.gap 0 ω} = ENNReal.ofReal (1 / 8) := by
  rw [count_zero_tail]
  have h : P {ω | process.gap 0 ω = 0} = ENNReal.ofReal (1 / 2) := by
    change P {ω : ℕ → ℝ≥0 | (ω 0 : ℝ) = 0} = _
    simp only [NNReal.coe_eq_zero]
    rw [(coord 0).measure_eq (p := fun x ↦ x = 0) (measurableSet_singleton 0)]
    change ν {0} = _
    rw [bernoulliMeasure_apply_of_mem_of_notMem half (measurableSet_singleton _) (by simp)
      (by norm_num), ENNReal.coe_nnreal_eq]; rfl
  rw [h, ← ENNReal.ofReal_pow (by norm_num)]; norm_num
