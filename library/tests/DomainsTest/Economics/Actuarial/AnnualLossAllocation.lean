/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.AnnualLossAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for annual loss allocation -/

namespace DomainsTest.Economics.Actuarial

open Domains.Economics.Actuarial MathlibExt.Probability.Finance.OptionPayoffs

-- Two occurrences of `3` under an uncapped deductible of `2`: the insurer pays `1 + 1` per
-- occurrence but `6 - 2` in aggregate, so the same annual total gives different payments.
example : annualLossAllocation .perOccurrence 2 none 0 ![3, 3] = (4, 2) ∧
    annualLossAllocation .annualAggregate 2 none 0 ![3, 3] = (2, 4) := by
  norm_num [annualLossAllocation, europeanCallPayoff, Fin.sum_univ_two]

-- A layer of width `2` above a deductible of `1`: two occurrences of `4` give `2 + 2` per
-- occurrence but `min (8 - 1) 2 = 2` in aggregate. The ineligible loss `5` is always retained.
example : annualLossAllocation .perOccurrence 1 (some 2) 5 ![4, 4] = (9, 4) ∧
    annualLossAllocation .annualAggregate 1 (some 2) 5 ![4, 4] = (11, 2) := by
  norm_num [annualLossAllocation, retainedLoss, cededLoss, europeanCallPayoff, Fin.sum_univ_two]

-- In either account the retained loss and the insurer payment add up to the gross loss.
example (unit : ApplicationUnit) (d : ℝ) (L : Option ℝ) (u : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (annualLossAllocation unit d L u x).1 + (annualLossAllocation unit d L u x).2 =
      u + ∑ i, x i := by
  cases unit <;> cases L <;>
    simp [annualLossAllocation, retainedLoss, Finset.sum_sub_distrib] <;> ring

-- For nonnegative losses, a nonnegative deductible and a positive limit, the policyholder
-- retains at least the ineligible loss.
example (unit : ApplicationUnit) {d : ℝ} {L : Option ℝ} (u : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hd : 0 ≤ d) (hL : ∀ l ∈ L, 0 < l) (hx : ∀ i, 0 ≤ x i) :
    u ≤ (annualLossAllocation unit d L u x).1 := by
  have hret : ∀ s, 0 ≤ s → 0 ≤ (match L with
      | some L => retainedLoss d L 1 s
      | none => s - europeanCallPayoff s d) := by
    intro s hs
    cases L with
    | some l => exact retainedLoss_nonneg hd (hL l rfl).le zero_le_one le_rfl hs
    | none => exact sub_nonneg.mpr (max_le (by linarith) hs)
  cases unit with
  | perOccurrence =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hret (x i) (hx i))
  | annualAggregate =>
    exact le_add_of_nonneg_right (hret _ (Finset.sum_nonneg fun i _ => hx i))

-- A year with no occurrence: the insurer pays nothing and the policyholder keeps the ineligible
-- loss.
example (unit : ApplicationUnit) {d : ℝ} {L : Option ℝ} (u : ℝ) (hd : 0 ≤ d)
    (hL : ∀ l ∈ L, 0 < l) : annualLossAllocation unit d L u ![] = (u, 0) := by
  cases unit <;> cases L with
  | none => simp [annualLossAllocation, europeanCallPayoff, hd]
  | some l =>
    have hl := (hL l rfl).le
    simp [annualLossAllocation, retainedLoss, cededLoss, europeanCallPayoff, hd, hl]

end DomainsTest.Economics.Actuarial
