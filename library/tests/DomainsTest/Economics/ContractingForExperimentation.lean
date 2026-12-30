/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.ContractingForExperimentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for contracting for experimentation

The environment `testEnv δ` has `β₀ = μ₀ = 1/2`, `λ_L = 1/4`, `λ_H = 1/2`, `c = 1/16` and discount
factor `δ`. Every test below that involves it takes `δ = 1` unless it says otherwise.

* `testEnv 1` is admissible, and experimentation is efficient for both abilities in it.
* The high type's beliefs are `1/2, 1/2, 1/3, 1/5, 1/9` in periods `0, …, 4`; its belief in period
  `3` also equals `β (1 - λ_H) / (β (1 - λ_H) + (1 - β))` at `β = 1/3`, its belief in period `2`.
  The low type's belief in period `2` is `3/7`.
* `t̄_H = 3` and `t̄_L = 4` are the first-best stopping times, with `t̄_H < t̄_L`, and
  `S̄_H = 37/128` and `S̄_L = 269/2048` are the first-best surpluses.
* Under the one-period contract that pays `1` on success and nothing otherwise, the high type gets
  `3/16` by working and `0` by shirking, the principal gets `0` from the high type's working, and
  working is an optimal plan for the high type. For the high type, the plan that works in its one
  period has surplus `3/16`.
* The plan `(1, 0, 1)` works in two periods. For the high type, the plans `(1, 0)` and `(0, 1)` have
  the same surplus, and with `δ = 9/10` the plan `(0, 1)` has a smaller surplus than `(1, 0)`.
* Every optimal menu of the program without moral hazard gives the principal the value
  `μ₀ S̄_H + (1 - μ₀) S̄_L`.
* Three helper facts compute `Finset.Iio` in `Fin 1` and `Fin 2`.
-/

@[expose] public section

open Finset Domains.Economics.ContractingForExperimentation

namespace DomainsTest.Economics.ContractingForExperimentation

/-- The success probabilities `λ_L = 1/4` and `λ_H = 1/2`. -/
noncomputable def testSuccessProb : Ability → ℝ
  | .low => 1 / 4
  | .high => 1 / 2

/-- The environment with `β₀ = μ₀ = 1/2`, `λ_L = 1/4`, `λ_H = 1/2`, `c = 1/16` and `δ` given. -/
noncomputable def testEnv (δ : ℝ) : Environment :=
  ⟨1 / 2, 1 / 2, testSuccessProb, 1 / 16, δ⟩

/-- The test environment with discount factor `1` is admissible. -/
theorem testEnv_isAdmissible : (testEnv 1).IsAdmissible where
  goodPrior_pos := by norm_num [testEnv]
  goodPrior_lt_one := by norm_num [testEnv]
  highPrior_pos := by norm_num [testEnv]
  highPrior_lt_one := by norm_num [testEnv]
  successProb_low_pos := by norm_num [testEnv, testSuccessProb]
  successProb_low_lt_high := by norm_num [testEnv, testSuccessProb]
  successProb_high_lt_one := by norm_num [testEnv, testSuccessProb]
  cost_pos := by norm_num [testEnv]
  discount_pos := by norm_num [testEnv]
  discount_le_one := by norm_num [testEnv]

/-- Experimentation is efficient for both abilities in the test environment. -/
theorem testEnv_experimentationIsEfficient : (testEnv 1).ExperimentationIsEfficient := by
  intro θ
  cases θ <;> norm_num [testEnv, testSuccessProb]

/-! ### Beliefs and first-best stopping times -/

example : belief (testEnv 1) .high 0 = 1 / 2 := by norm_num [belief, testEnv]
example : belief (testEnv 1) .high 1 = 1 / 2 := by norm_num [belief, testEnv]
example : belief (testEnv 1) .high 2 = 1 / 3 := by norm_num [belief, testEnv, testSuccessProb]
example : belief (testEnv 1) .high 3 = 1 / 5 := by norm_num [belief, testEnv, testSuccessProb]
example : belief (testEnv 1) .high 4 = 1 / 9 := by norm_num [belief, testEnv, testSuccessProb]
example : belief (testEnv 1) .low 2 = 3 / 7 := by norm_num [belief, testEnv, testSuccessProb]

-- Bayes' rule from period `2` to period `3` for the high type: `(1/3)(1/2) / ((1/3)(1/2) + 2/3)`.
example : belief (testEnv 1) .high 3 =
    (1 / 3) * (1 / 2) / ((1 / 3) * (1 / 2) + (1 - 1 / 3)) := by
  norm_num [belief, testEnv, testSuccessProb]

/-- In the test environment, the high ability's first-best stopping time is `3`. -/
theorem firstBestStop_high : firstBestStop (testEnv 1) .high = 3 := by
  have h := mem_iff_le_firstBestStop (E := testEnv 1) (θ := .high) (by norm_num [testEnv])
    (by norm_num [testEnv]) (by norm_num [testEnv, testSuccessProb])
    (by norm_num [testEnv, testSuccessProb]) (by norm_num [testEnv])
    (by norm_num [testEnv, testSuccessProb])
  have h3 : 3 ≤ firstBestStop (testEnv 1) .high :=
    (h 3).1 (by norm_num [belief, testEnv, testSuccessProb])
  have h4 : ¬ 4 ≤ firstBestStop (testEnv 1) .high :=
    fun h' => absurd ((h 4).2 h') (by norm_num [belief, testEnv, testSuccessProb])
  omega

/-- In the test environment, the low ability's first-best stopping time is `4`. -/
theorem firstBestStop_low : firstBestStop (testEnv 1) .low = 4 := by
  have h := mem_iff_le_firstBestStop (E := testEnv 1) (θ := .low) (by norm_num [testEnv])
    (by norm_num [testEnv]) (by norm_num [testEnv, testSuccessProb])
    (by norm_num [testEnv, testSuccessProb]) (by norm_num [testEnv])
    (by norm_num [testEnv, testSuccessProb])
  have h4 : 4 ≤ firstBestStop (testEnv 1) .low :=
    (h 4).1 (by norm_num [belief, testEnv, testSuccessProb])
  have h5 : ¬ 5 ≤ firstBestStop (testEnv 1) .low :=
    fun h' => absurd ((h 5).2 h') (by norm_num [belief, testEnv, testSuccessProb])
  omega

-- Here the more able type has the shorter first-best experimentation.
example : firstBestStop (testEnv 1) .high < firstBestStop (testEnv 1) .low := by
  rw [firstBestStop_high, firstBestStop_low]
  norm_num

example : firstBestSurplus (testEnv 1) .high = 37 / 128 := by
  rw [firstBestSurplus, firstBestStop_high]
  norm_num [sum_range_succ, testEnv, testSuccessProb]

/-! ### Payoffs of a one-period bonus contract -/

/-- The one-period contract that pays `1` on success and nothing otherwise. -/
noncomputable abbrev oneBonus : Contract :=
  ⟨1, 0, fun _ => 1, fun _ => 0⟩

/-- No index of `Fin 1` lies below `0`. -/
theorem Iio_zero_one : Finset.Iio (0 : Fin 1) = ∅ := by decide

/-- With the one-period bonus contract, the high ability's payoff from working is `3 / 16`. -/
theorem agentPayoff_oneBonus_work :
    agentPayoff (testEnv 1) .high oneBonus (fun _ => true) = 3 / 16 := by
  simp only [agentPayoff, Fin.sum_univ_one, Fin.val_zero, Iio_zero_one, Finset.prod_empty]
  norm_num [testEnv, testSuccessProb]

example : principalPayoff (testEnv 1) .high oneBonus (fun _ => true) = 0 := by
  simp only [principalPayoff, Fin.sum_univ_one, Fin.val_zero, Iio_zero_one, Finset.prod_empty]
  norm_num [testEnv, testSuccessProb]

example : surplus (testEnv 1) .high (fun _ : Fin 1 => true) = 3 / 16 := by
  simp only [surplus, Fin.sum_univ_one, Fin.val_zero, Iio_zero_one, Finset.prod_empty]
  norm_num [testEnv, testSuccessProb]

/-- With the one-period bonus contract, the high ability's payoff from shirking is `0`. -/
theorem agentPayoff_oneBonus_shirk :
    agentPayoff (testEnv 1) .high oneBonus (fun _ => false) = 0 := by
  simp only [agentPayoff, Fin.sum_univ_one, Fin.val_zero, Iio_zero_one, Finset.prod_empty]
  norm_num [testEnv]

example : IsOptimalPlan (testEnv 1) .high oneBonus (fun _ => true) := by
  intro a
  rw [agentPayoff_oneBonus_work]
  have ha : a = (fun _ => a 0) := funext fun i => by rw [Subsingleton.elim i 0]
  rw [ha]
  cases a 0
  · rw [agentPayoff_oneBonus_shirk]
    norm_num
  · rw [agentPayoff_oneBonus_work]

/-! ### Effort plans with a gap -/

example : EffortPlan.workCount (T := 3) ![true, false, true] = 2 := by decide

/-- No index of `Fin 2` lies below `0`. -/
theorem Iio_zero_two : Finset.Iio (0 : Fin 2) = ∅ := by decide

/-- The only index of `Fin 2` below `1` is `0`. -/
theorem Iio_one_two : Finset.Iio (1 : Fin 2) = {0} := by decide

example : surplus (testEnv 1) .high ![true, false] = surplus (testEnv 1) .high ![false, true] := by
  simp only [surplus, Fin.sum_univ_two, Iio_zero_two, Iio_one_two, Finset.prod_empty,
    Finset.prod_singleton]
  norm_num [testEnv, testSuccessProb]

example : surplus (testEnv (9 / 10)) .high ![false, true] <
    surplus (testEnv (9 / 10)) .high ![true, false] := by
  simp only [surplus, Fin.sum_univ_two, Iio_zero_two, Iio_one_two, Finset.prod_empty,
    Finset.prod_singleton]
  norm_num [testEnv, testSuccessProb]

/-! ### The benchmark without moral hazard -/

example (m : Menu)
    (hm : IsOptimalFor (testEnv 1) (Menu.IsFeasibleWithContractibleEffort (testEnv 1)) m) :
    m.principalValue (testEnv 1) = 1 / 2 * firstBestSurplus (testEnv 1) .high
      + (1 - 1 / 2) * firstBestSurplus (testEnv 1) .low := by
  obtain ⟨m₀, hm₀, hfb, hext⟩ :=
    firstBest_of_contractibleEffort testEnv_isAdmissible testEnv_experimentationIsEfficient
  have hval := Menu.principalValue_eq_of_implementsFirstBest hfb hext
  have hle := principalValue_le_of_isIndividuallyRational (E := testEnv 1)
    (by norm_num [testEnv]) (by norm_num [testEnv]) (by norm_num [testEnv])
    (by norm_num [testEnv]) (fun θ => by cases θ <;> norm_num [testEnv, testSuccessProb])
    (fun θ => by cases θ <;> norm_num [testEnv, testSuccessProb]) (by norm_num [testEnv])
    (by norm_num [testEnv]) (by norm_num [testEnv]) hm.1.1
  have hge := hm.2 m₀ hm₀.1
  have hμ : (testEnv 1).highPrior = 1 / 2 := rfl
  rw [hμ] at hval hle
  linarith

example : firstBestSurplus (testEnv 1) .low = 269 / 2048 := by
  rw [firstBestSurplus, firstBestStop_low]
  norm_num [sum_range_succ, testEnv, testSuccessProb]

end DomainsTest.Economics.ContractingForExperimentation
