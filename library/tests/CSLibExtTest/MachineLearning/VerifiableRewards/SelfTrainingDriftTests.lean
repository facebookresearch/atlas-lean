/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.SelfTrainingDrift
import Mathlib.Tactic

/-!
# Self-training drift: tests

* With one sample (`N = 1`), the empirical law of the sample is the point mass at the answer drawn.
* A process that satisfies the hypotheses, with two answers, `x₀ = (1/2, 1/2)`, one sample per
  step and `α = 1`, `β = 0`: the probability space is the set of the two answers with the law `x₀`,
  the answer sampled at every step is the outcome `ω`, and the filtration is trivial at step `0`
  and complete afterwards. The second theorem applies: the mean diversity after one step is `0`,
  and the policy collapses onto answer `0` with probability `1/2`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SelfTrainingDriftTests

open Finset MeasureTheory Filter Topology Cslib.MachineLearning.VerifiableRewards.SelfTraining
open scoped ENNReal

/-! ### One sample -/

example {Y : Type*} [DecidableEq Y] (a y : Y) :
    freq (fun _ : Fin 1 ↦ a) y = if a = y then 1 else 0 := by
  by_cases h : a = y <;> simp [MathlibExt.InformationTheory.LossPerToken.empiricalLaw, h]

/-! ### A process with `α = 1` -/

-- The law `(1/2, 1/2)` on the two answers.
private noncomputable def coin : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1⟩

-- The filtration that is trivial at step `0` and complete afterwards.
private def fil : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) where
  seq t := if t = 0 then ⊥ else ⊤
  mono' i j hij := by
    show (if i = 0 then ⊥ else ⊤) ≤ (if j = 0 then ⊥ else ⊤)
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' i := by
    show (if i = 0 then ⊥ else ⊤) ≤ _
    split_ifs
    · exact bot_le
    · exact le_rfl

private theorem fil_zero : fil 0 = ⊥ := by
  show (if (0 : ℕ) = 0 then (⊥ : MeasurableSpace (Fin 2)) else ⊤) = ⊥
  simp

private theorem fil_succ (t : ℕ) : fil (t + 1) = ⊤ := by
  show (if t + 1 = 0 then (⊥ : MeasurableSpace (Fin 2)) else ⊤) = ⊤
  simp

private noncomputable def x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2

-- The answer sampled at every step is the outcome.
private def Zc : ℕ → Fin 2 → Fin 1 → Fin 2 := fun _ ω _ ↦ ω

private theorem Zc_eq (t : ℕ) (ω : Fin 2) : Zc t ω = fun _ ↦ ω := rfl

private theorem selfTrain_succ_eq (t : ℕ) (ω y : Fin 2) :
    selfTrain x₀ 1 0 Zc (t + 1) ω y = if ω = y then 1 else 0 := by
  by_cases h : ω = y <;>
    simp [selfTrain_succ, MathlibExt.InformationTheory.LossPerToken.empiricalLaw, Zc, h]

private theorem integral_coin (f : Fin 2 → ℝ) : ∫ ω, f ω ∂coin = (f 0 + f 1) / 2 := by
  rw [coin, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp
    ring
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

private theorem hZm : ∀ t z, MeasurableSet[fil (t + 1)] {ω | Zc t ω = z} := fun t z ↦ by
  rw [fil_succ]
  exact MeasurableSpace.measurableSet_top

private theorem hZ : ∀ t (g : (Fin 1 → Fin 2) → ℝ), coin[fun ω ↦ g (Zc t ω) | fil t] =ᵐ[coin]
    fun ω ↦ ∑ z, g z * ∏ i, selfTrain x₀ 1 0 Zc t ω (z i) := by
  intro t g
  have hsum : ∀ h : (Fin 1 → Fin 2) → ℝ, ∑ z, h z = h (fun _ ↦ 0) + h (fun _ ↦ 1) := fun h ↦ by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    rfl
  cases t with
  | zero =>
    rw [fil_zero, condExp_bot', integral_coin, probReal_univ, inv_one, one_smul]
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only
    rw [hsum]
    simp [selfTrain_zero, x₀, Zc_eq]
    ring
  | succ t =>
    have hm : fil (t + 1) ≤ (inferInstance : MeasurableSpace (Fin 2)) := fil.le _
    rw [condExp_of_stronglyMeasurable hm ?_ ?_]
    · refine Eventually.of_forall fun ω ↦ ?_
      dsimp only
      rw [hsum]
      simp only [selfTrain_succ_eq, Fin.prod_univ_one, Zc_eq]
      fin_cases ω <;> simp
    · rw [fil_succ]
      exact Measurable.stronglyMeasurable measurable_from_top
    · exact Integrable.of_finite

example :
    ∫ ω, diversity (selfTrain x₀ 1 0 Zc 1 ω) ∂coin = 0 ∧
      coin.real {ω | Tendsto (fun t ↦ selfTrain x₀ 1 0 Zc t ω 0) atTop (𝓝 1)} = 1 / 2 := by
  have h := selfTrain_collapse (P := coin) (ℱ := fil) (N := 1) le_rfl one_pos le_rfl
    (fun _ ↦ by norm_num [x₀]) (by simp [x₀]) hZm hZ
  refine ⟨?_, ?_⟩
  · rw [h.2.1 1]
    norm_num
  · rw [h.2.2.2 0]
    rfl

end CSLibExtTest.MachineLearning.VerifiableRewards.SelfTrainingDriftTests
