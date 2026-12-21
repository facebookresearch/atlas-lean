/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bernoulli conversion data for KL-UCB

These examples distinguish successes from arbitrary nonzero rewards, and check tied maxima,
empty, and inconsistent sample counts. On the A/B instance, whose arms convert with
probabilities `1/4` and `3/4`, they compute a reward law, the means and the largest mean, and
show that its reward stacks are almost surely binary, so that empirical conversion rates are
empirical means. They also evaluate the exploration budget at small and large times.
-/

open MeasureTheory ProbabilityTheory Filter Finset Topology
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB
open Cslib.MachineLearning.UCB (empMean stackLaw)

namespace CSLibExtTest.MachineLearning.KLUCB

/-! ### Counts and rates -/

/-- A fair conversion probability, shared by the numerical examples. -/
noncomputable def pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `ofCounts`: no samples give rate `0`. -/
example : ofCounts 0 0 = 0 := by ext; norm_num [ofCounts]

/-- `ofCounts`: inconsistent counts are capped at `1`. -/
example : ofCounts 3 2 = 1 := by ext; norm_num [ofCounts]

/-- `coe_ofCounts`: one success in three samples. -/
example : (ofCounts 1 3 : ℝ) = 1 / 3 := by
  simpa using coe_ofCounts (m := 1) (s := 3) (by decide)

/-- `stackHits_succ`, `stackHits_le`, `stackRate`: a reward `4` is not a conversion, so the
rewards `4, 1` of arm `0` give rate `1/2`. -/
example (x : ℕ → Fin 2 → ℝ) (h0 : x 0 0 = 4) (h1 : x 1 0 = 1) :
    (stackRate 0 2 x : ℝ) = 1 / 2 := by
  rw [stackRate, coe_ofCounts (stackHits_le ..)]
  have hh : stackHits 0 2 x = 1 := by
    rw [stackHits_succ, stackHits_succ, h0, h1]
    norm_num [stackHits]
  rw [hh]
  norm_num

/-- `stackHits_le`: there are at most as many conversions as observations, on any stack. -/
example (x : ℕ → Fin 3 → ℝ) : stackHits 2 7 x ≤ 7 := stackHits_le 2 7 x

/-- `coe_stackRate_eq_empMean` on a deterministic binary stack: the rewards `0, 1, 0` give
rate `1/3`. -/
example : (stackRate (0 : Fin 1) 3 (fun m _ ↦ if m = 1 then 1 else 0) : ℝ) = 1 / 3 := by
  rw [coe_stackRate_eq_empMean _ _ _ fun m _ ↦ by split_ifs <;> simp]
  simp [empMean]

/-- `measurable_stackHits`: "exactly two conversions among the first three rewards of arm `0`"
is an event. -/
example : MeasurableSet {x : ℕ → Fin 2 → ℝ | stackHits 0 3 x = 2} :=
  measurable_stackHits 0 3 (measurableSet_singleton 2)

/-- "The first two rewards of arm `1` have rate `1/2`" is an event. -/
example : MeasurableSet {x : ℕ → Fin 2 → ℝ | stackRate 1 2 x = ofCounts 1 2} :=
  ((measurable_of_countable (fun m ↦ ofCounts m 2)).comp (measurable_stackHits 1 2))
    (measurableSet_singleton _)

/-! ### Tied maxima -/

/-- `maxMean_bernoulliBandit`, `exists_eq_maxProb`: with two equal success probabilities the
largest mean is their common value. -/
example (p : unitInterval) : (bernoulliBandit (fun _ : Fin 2 ↦ p)).maxMean = (p : ℝ) := by
  rw [maxMean_bernoulliBandit]
  obtain ⟨_, h⟩ := exists_eq_maxProb (fun _ : Fin 2 ↦ p)
  rw [← h]

/-! ### The A/B instance -/

/-- The success probability `1/4`. -/
noncomputable def pA : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The success probability `3/4`. -/
noncomputable def pB : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The A/B instance: arm `0` converts with probability `1/4` and arm `1` with
probability `3/4`. -/
noncomputable def ab : Fin 2 → unitInterval := ![pA, pB]

/-- `law_bernoulliBandit`: arm `1` of the A/B instance puts mass `3/4` on the reward `1`. -/
example : ((bernoulliBandit ab).law 1).real {1} = 3 / 4 := by
  rw [law_bernoulliBandit, bernoulliMeasure_real_apply_of_mem_of_notMem (ab 1)
    (measurableSet_singleton 1) rfl (by norm_num)]
  rfl

/-- `mean_bernoulliBandit`: arm `0` of the A/B instance has mean `1/4`. -/
example : (bernoulliBandit ab).mean 0 = 1 / 4 := by
  rw [mean_bernoulliBandit]
  rfl

/-- `le_maxProb` and `exists_eq_maxProb`: the largest success probability of the A/B instance
is `3/4`. -/
theorem maxProb_ab : maxProb ab = pB := by
  refine le_antisymm ?_ (le_maxProb ab 1)
  obtain ⟨i, hi⟩ := exists_eq_maxProb ab
  rw [← hi]
  fin_cases i
  · exact show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num
  · exact le_rfl

/-- `maxMean_bernoulliBandit`: the largest mean of the A/B instance is `3/4`. -/
example : (bernoulliBandit ab).maxMean = 3 / 4 := by
  rw [maxMean_bernoulliBandit, maxProb_ab]
  rfl

/-- `hasFiniteMeans_bernoulliBandit`: every policy has nonnegative regret on the A/B
instance. -/
example (π : Policy 2) (n : ℕ) : 0 ≤ regret (bernoulliBandit ab) π n :=
  regret_nonneg _ _ (hasFiniteMeans_bernoulliBandit ab) n

/-- `ae_binary_stack`: almost surely no reward of arm `1` of the A/B instance equals `1/2`. -/
example : ∀ᵐ x ∂stackLaw (bernoulliBandit ab), ∀ m, x m 1 ≠ 1 / 2 :=
  (ae_binary_stack ab).mono fun x hx m ↦ by rcases hx m 1 with h | h <;> rw [h] <;> norm_num

/-- `ae_binary_stack` and `coe_stackRate_eq_empMean`: on the A/B instance, almost surely the
empirical conversion rate of arm `1` on its first five rewards is their empirical mean. -/
example : ∀ᵐ x ∂stackLaw (bernoulliBandit ab),
    (stackRate 1 5 x : ℝ) = empMean (fun m ↦ x m 1) 5 :=
  (ae_binary_stack ab).mono fun x hx ↦ coe_stackRate_eq_empMean 1 5 x fun m _ ↦ hx m 1

/-! ### The exploration budget -/

/-- `budget` at time `1` is `0`. -/
example : budget 1 = 0 := by simp [budget]

/-- `log_le_budget`: the budget at time `3` exceeds `1`, since `log 3 > 1`. -/
example : 1 < budget 3 := by
  have h : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h' := log_le_budget (t := 3) le_rfl
  simp only [Nat.cast_ofNat] at h'
  exact h.trans_le h'

/-- `budget_mono`: the budget grows from time `3` to time `100`. -/
example : budget 3 ≤ budget 100 := budget_mono le_rfl (by norm_num)

/-- `tendsto_budget_div_log`: eventually the budget is at most twice the logarithm. -/
example : ∀ᶠ n : ℕ in atTop, budget n ≤ 2 * Real.log n := by
  filter_upwards [tendsto_budget_div_log.eventually (Iio_mem_nhds one_lt_two),
    eventually_ge_atTop 2] with n hn hn2
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  exact (div_le_iff₀ hL).1 (le_of_lt hn)

end CSLibExtTest.MachineLearning.KLUCB
