/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OptimisticOptimization.ParallelOptimizers
import Mathlib.Tactic

/-!
# Several optimizers in parallel: tests

Two points, `true` and `false`. An evaluation at `true` returns a fair coin in `{0, 1}`, of mean
`1/2`; an evaluation at `false` returns `0`. Two algorithms run in parallel with `m` evaluations
each: the first always evaluates `true`; the second is adaptive, and evaluates `true` again after a
reward at least `1/2` and `false` otherwise. Their histories are drawn independently, and the kept
algorithm has maximal average reward, allowing ties. Both theorems on probabilities apply, with
every hypothesis proved.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.ParallelOptimizersTests

open MeasureTheory ProbabilityTheory unitInterval Cslib.MachineLearning.OptimisticOptimization

open scoped ENNReal

-- A fair coin with values `0` and `1` in `[0, 1]`.
private noncomputable def coin : Measure I := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

private instance : IsProbabilityMeasure coin :=
  ⟨by
    simp only [coin, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The law of the reward: a fair coin at `true`, `0` at `false`.
private noncomputable def rewardLaw (x : Bool) : Measure I := if x then coin else Measure.dirac 0

private instance (x : Bool) : IsProbabilityMeasure (rewardLaw x) := by
  cases x <;> simp only [rewardLaw] <;> infer_instance

-- The noisy evaluations of the example.
private noncomputable def ν : NoisyEvaluations Bool where
  kernel := Kernel.ofFunOfCountable rewardLaw
  isMarkovKernel_kernel := ⟨fun x ↦ by
    change IsProbabilityMeasure (rewardLaw x)
    infer_instance⟩

-- The first algorithm: always `true`.
private noncomputable def alwaysTrue : Strategy Bool where
  kernel _ := Kernel.const _ (Measure.dirac true)
  isMarkovKernel_kernel _ := inferInstance

-- The choice of the adaptive algorithm: `true` first, then `true` after a reward at least `1/2`.
private noncomputable def adaptiveChoice : ∀ t, History Bool t → Bool
  | 0, _ => true
  | t + 1, h => if (1 / 2 : ℝ) ≤ ((h (Fin.last t)).2 : ℝ) then true else false

private theorem measurable_adaptiveChoice : ∀ t, Measurable (adaptiveChoice t)
  | 0 => measurable_const
  | _ + 1 => Measurable.ite (measurableSet_le measurable_const
      (measurable_subtype_coe.comp (measurable_pi_apply _).snd)) measurable_const measurable_const

-- The second algorithm, adaptive.
private noncomputable def adaptive : Strategy Bool where
  kernel t := Kernel.deterministic (adaptiveChoice t) (measurable_adaptiveChoice t)
  isMarkovKernel_kernel _ := inferInstance

-- The two algorithms.
private noncomputable def algs : Fin 2 → Strategy Bool := ![alwaysTrue, adaptive]

-- The joint law of the two histories: independent draws.
private noncomputable def joint (m : ℕ) : Measure (History Bool m × History Bool m) :=
  (interaction ν (algs 0) m).prod (interaction ν (algs 1) m)

private instance (m : ℕ) : IsProbabilityMeasure (joint m) := by
  unfold joint
  infer_instance

-- The two histories.
private def hist (m : ℕ) : Fin 2 → History Bool m × History Bool m → History Bool m :=
  ![Prod.fst, Prod.snd]

-- The kept algorithm: one with maximal average reward, allowing ties.
private noncomputable def kept (m : ℕ) (ω : History Bool m × History Bool m) : Fin 2 :=
  if avgReward ω.2 ≤ avgReward ω.1 then 0 else 1

private theorem measurable_hist (m : ℕ) (i : Fin 2) : Measurable (hist m i) := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private theorem map_hist (m : ℕ) (i : Fin 2) :
    (joint m).map (hist m i) = interaction ν (algs i) m := by
  fin_cases i
  · simp [hist, joint, Measure.map_fst_prod]
  · simp [hist, joint, Measure.map_snd_prod]

private theorem kept_spec (m : ℕ) (ω : History Bool m × History Bool m) (i : Fin 2) :
    avgReward (hist m i ω) ≤ avgReward (hist m (kept m ω) ω) := by
  unfold kept
  split_ifs with h <;> fin_cases i <;> simp [hist] at h ⊢ <;> linarith

example (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    joint m {ω | ∃ j, avgRegret ν (hist m j ω) +
        2 * Real.sqrt (Real.log (2 * Fintype.card (Fin 2) / δ) / (2 * m)) <
          avgRegret ν (hist m (kept m ω) ω)} ≤ ENNReal.ofReal δ :=
  measure_avgRegret_gt_le ν algs (measurable_hist m) (map_hist m) (kept_spec m) hδ

example (m : ℕ) (j : Fin 2) :
    ∫⁻ ω, ENNReal.ofReal (avgRegret ν (hist m (kept m ω) ω)) ∂joint m ≤
      ENNReal.ofReal (∫ ω, avgRegret ν (hist m j ω) ∂joint m +
        Real.sqrt (Real.log 2 / (2 * m))) := by
  have h := lintegral_avgRegret_le ν algs (measurable_hist m) (map_hist m) (kept_spec m) j
  simpa using h

end CSLibExtTest.MachineLearning.OptimisticOptimization.ParallelOptimizersTests
