/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.BudgetedPulls
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tests for pulling arms with a budget

* Three arms with means `1`, `1/2`, `1/20` (rewards fixed at these values) and costs `4`, `1`,
  `1/2`, with the budget `8` and `16` rounds: pulling only one arm collects `2`, `4` or `4/5`, and
  every policy collects at most `5`, the budget times the best ratio `1/2` plus the largest mean
  `1`.
* A first pull of random cost `1` or `3` with probability `1/2` and a second pull of cost `2`,
  each with reward `1`, with the budget `2`: the second pull is made only after a first pull of
  cost `1`, and the expected reward `3/2` is at most `1/2` times the expected cost `3`, with
  equality.
-/

namespace CSLibExtTest.MachineLearning.Bandit.BudgetedPulls

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.BudgetedPulls

-- Three arms whose rewards are fixed at `1`, `1/2` and `1/20`.
private noncomputable def fixedRewards : StochasticBandit 3 where
  law i := Measure.dirac (![1, 1 / 2, 1 / 20] i)
  isProbabilityMeasure_law _ := inferInstance

-- The fixed rewards have finite means.
private theorem fixedRewards_hasFiniteMeans : fixedRewards.HasFiniteMeans := fun _ ↦
  integrable_dirac (by simp)

-- The means of the fixed rewards.
private theorem fixedRewards_mean : fixedRewards.mean = ![1, 1 / 2, 1 / 20] := by
  funext i
  simp [StochasticBandit.mean, fixedRewards]

/-- Three arms with means `1`, `1/2`, `1/20` and costs `4`, `1`, `1/2`, with the budget `8` and
`16` rounds: pulling only one arm collects `2`, `4` or `4/5`, and every policy at most `5`. -/
example :
    ∫ h, budgetedReward ![4, 1, 1 / 2] 8 h ∂canonicalLaw fixedRewards (armPolicy 0) 16 = 2 ∧
      ∫ h, budgetedReward ![4, 1, 1 / 2] 8 h ∂canonicalLaw fixedRewards (armPolicy 1) 16 = 4 ∧
      ∫ h, budgetedReward ![4, 1, 1 / 2] 8 h ∂canonicalLaw fixedRewards (armPolicy 2) 16 = 4 / 5 ∧
      ∀ π : Policy 3,
        ∫ h, budgetedReward ![4, 1, 1 / 2] 8 h ∂canonicalLaw fixedRewards π 16 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := budgeted_three_arms fixedRewards fixedRewards_hasFiniteMeans
    fixedRewards_mean (m := 2) (n := 16) (by norm_num)
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

-- A fair coin.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

-- Nothing is known before the first pull, and the coin is known after it.
private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else ⊤
  mono' := by
    intro s t hst
    by_cases hs : s = 0
    · simp [hs]
    · have ht : t ≠ 0 := by omega
      simp [hs, ht]
  le' t := by
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ite_false]; exact le_top

-- The cost of the pull `t`: `3` or `1` for the first pull, `2` afterwards.
private def coinCost (t : ℕ) (ω : Bool) : ℝ := if t = 0 then (if ω then 3 else 1) else 2

-- The number of pulls with the budget `2`: one after a first pull of cost `3`, two otherwise.
private def coinStop (ω : Bool) : ℕ := if ω then 1 else 2

/-- A first pull of random cost `1` or `3` and a second pull of cost `2`, each with reward `1`,
with the budget `2`: the expected reward is at most `1/2` times the expected cost. -/
example : ∫ ω, ∑ _t ∈ range (coinStop ω), (1 : ℝ) ∂coin.toMeasure ≤
    1 / 2 * ∫ ω, ∑ t ∈ range (coinStop ω), coinCost t ω ∂coin.toMeasure := by
  refine integral_sum_range_le_mul coinFiltration (r := fun _ _ ↦ 1) (n := 2)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun t ↦ ?_) (fun t ↦ ?_)
    (fun ω ↦ by cases ω <;> simp [coinStop])
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have e : coinFiltration 0 = ⊥ := rfl
      rw [e, condExp_bot', condExp_bot']
      refine ae_of_all _ fun ω ↦ ?_
      simp only [probReal_univ, inv_one, one_smul]
      simp only [PMF.integral_eq_sum, Fintype.sum_bool, coin, coinCost, PMF.ofFintype_apply]
      norm_num
    · have e : coinFiltration t = ⊤ := by simp [coinFiltration, ht.ne']
      have hm : coinFiltration t ≤ (inferInstance : MeasurableSpace Bool) := coinFiltration.le t
      rw [condExp_of_stronglyMeasurable hm (by rw [e]; exact stronglyMeasurable_const)
        Integrable.of_finite, condExp_of_stronglyMeasurable hm (by
          rw [e]; exact (measurable_of_finite _).stronglyMeasurable) Integrable.of_finite]
      refine ae_of_all _ fun ω ↦ ?_
      simp [coinCost, ht.ne']
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [show {ω : Bool | 0 < coinStop ω} = Set.univ by
        ext ω; cases ω <;> simp [coinStop]]
      exact MeasurableSet.univ
    · have e : coinFiltration t = ⊤ := by simp [coinFiltration, ht.ne']
      rw [e]
      exact MeasurableSpace.measurableSet_top

/-- In the same example the bound is attained: the expected reward is `3/2` and the expected cost
is `3`. -/
example : ∫ ω, ∑ _t ∈ range (coinStop ω), (1 : ℝ) ∂coin.toMeasure = 3 / 2 ∧
    ∫ ω, ∑ t ∈ range (coinStop ω), coinCost t ω ∂coin.toMeasure = 3 := by
  constructor <;>
  · simp only [PMF.integral_eq_sum, Fintype.sum_bool, coin, PMF.ofFintype_apply, coinStop,
      coinCost]
    norm_num [Finset.sum_range_succ]

end CSLibExtTest.MachineLearning.Bandit.BudgetedPulls
