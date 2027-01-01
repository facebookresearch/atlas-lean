/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.LimitedAdvice
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for limited advice

Two experts, one looked at in each round: a fair coin per round says which one, the coins being
independent, so that every hypothesis of the statements is proved.

* Each expert is looked at with probability `1/2`, as for a uniformly random set of one expert out
  of two.
* With one round, the learner follows each expert with probability `1/2`, whatever it saw, so its
  expected regret against expert `i` is `(ℓ(0) + ℓ(1)) / 2 - ℓ(i)`.
* The tuned bound for two experts, one looked at, is `√(4 n log 2)`.
-/

open Finset MeasureTheory ProbabilityTheory unitInterval
open Cslib.MachineLearning.Bandit.LimitedAdvice

namespace CSLibExtTest.MachineLearning.Bandit.LimitedAdvice

/-- The probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The law of `n` independent fair coins. -/
noncomputable def coins (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false half

/-- The experts looked at in round `t`: expert `0` if the coin shows `true`, expert `1` if not. -/
def looked {n : ℕ} (t : Fin n) (ω : Fin n → Bool) : Fin 2 → Bool := ![ω t, !ω t]

/-- The looked-at experts are measurable. -/
theorem looked_measurable {n : ℕ} (t : Fin n) : Measurable (looked t) :=
  (Measurable.of_discrete (f := fun b : Bool => (![b, !b] : Fin 2 → Bool))).comp
    (measurable_pi_apply t)

/-- The looked-at experts of the rounds are independent. -/
theorem looked_indep (n : ℕ) : iIndepFun (fun t : Fin n => looked t) (coins n) :=
  iIndepFun_pi (X := fun _ b => ![b, !b]) fun _ => Measurable.of_discrete.aemeasurable

/-- **Each expert is looked at with probability `1/2`.** -/
theorem looked_prob {n : ℕ} (t : Fin n) (q : Fin 2) :
    (coins n).real {ω | looked t ω q = true} = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
  have hmap : (coins n).map (Function.eval t) = bernoulliMeasure true false half := by
    rw [coins, Measure.pi_map_eval]
    simp
  have e : ∀ b : Bool, (coins n).real {ω | ω t = b} =
      (bernoulliMeasure true false half).real {b} := fun b => by
    rw [← hmap, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _)]
    rfl
  fin_cases q
  · have h : {ω : Fin n → Bool | looked t ω 0 = true} = {ω | ω t = true} := by
      ext ω
      simp [looked]
    simp only [Fin.zero_eta, Fin.isValue] at h ⊢
    rw [h, e, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
      (by simp)]
    simp [half]
  · have h : {ω : Fin n → Bool | looked t ω 1 = true} = {ω | ω t = false} := by
      ext ω
      simp [looked]
    simp only [Fin.mk_one, Fin.isValue] at h ⊢
    rw [h, e, bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) rfl]
    simp [half]
    norm_num

/-- **One round.** With one round, the learner follows each expert with probability `1/2`,
whatever it looks at. -/
theorem learnerLoss_one_round (η ρ : ℝ) (ℓ : Fin 1 → Fin 2 → ℝ) (o : Fin 1 → Fin 2 → Bool) :
    learnerLoss η ρ ℓ o = (ℓ 0 0 + ℓ 0 1) / 2 := by
  simp [learnerLoss, hedgeProb, Fin.sum_univ_two]
  ring

/-- **The expected regret with one round.** For two experts, one looked at, and one round, the
expected regret against expert `i` is `(ℓ(0) + ℓ(1)) / 2 - ℓ(i)`, below the tuned bound
`√(4 log 2)`. -/
theorem regret_one_round (ℓ : Fin 1 → Fin 2 → ℝ) (hℓ : ∀ t q, ℓ t q ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin 2) :
    ∫ ω, learnerLoss (√(2 * 1 * Real.log 2 / (2 * 1))) (1 / 2) ℓ (fun t => looked t ω)
        ∂coins 1 - ∑ t, ℓ t q = (ℓ 0 0 + ℓ 0 1) / 2 - ℓ 0 q ∧
      (ℓ 0 0 + ℓ 0 1) / 2 - ℓ 0 q ≤ √(2 * (2 / 1) * 1 * Real.log 2) := by
  have h := (limited_advice_tuned (μ := coins 1) (fun t => looked_measurable t) (looked_indep 1)
    hℓ (le_refl 1) (fun t q => looked_prob t q) q).2.1
  have hc : ∫ ω, learnerLoss (√(2 * 1 * Real.log 2 / (2 * 1))) (1 / 2) ℓ (fun t => looked t ω)
      ∂coins 1 = (ℓ 0 0 + ℓ 0 1) / 2 := by
    simp only [learnerLoss_one_round, integral_const, smul_eq_mul]
    have : IsProbabilityMeasure (coins 1) := (looked_indep 1).isProbabilityMeasure
    simp [measureReal_def]
  refine ⟨by rw [hc, Fin.sum_univ_one], ?_⟩
  push_cast at h
  rw [hc, Fin.sum_univ_one] at h
  convert h using 2

/-- **The tuned bound for two experts, one looked at.** -/
theorem tuned_two_experts {n : ℕ} (ℓ : Fin n → Fin 2 → ℝ) (hℓ : ∀ t q, ℓ t q ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin 2) :
    ∫ ω, learnerLoss (√(2 * 1 * Real.log 2 / (2 * n))) (1 / 2) ℓ (fun t => looked t ω) ∂coins n -
      ∑ t, ℓ t q ≤ √(4 * n * Real.log 2) := by
  have h := (limited_advice_tuned (μ := coins n) (fun t => looked_measurable t) (looked_indep n)
    hℓ (le_refl 1) (fun t q => looked_prob t q) q).2.1
  push_cast at h
  convert h using 2
  ring_nf

/-- **One expert out of two.** A uniformly random set of one expert out of two contains each
expert with probability `1/2`. -/
theorem uniform_one_of_two (q : Fin 2) :
    (((univ.powersetCard 1).filter (fun T => q ∈ T)).card : ℝ) /
      ((univ : Finset (Fin 2)).powersetCard 1).card = 1 / 2 := by
  have h := (limited_advice_tuned (μ := coins 1) (fun t => looked_measurable t) (looked_indep 1)
    (ℓ := fun _ _ => 0) (fun _ _ => by simp) (le_refl 1) (fun t q => looked_prob t q) q).2.2
    (by norm_num)
  push_cast at h
  exact h

end CSLibExtTest.MachineLearning.Bandit.LimitedAdvice
