/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.UniversalRestart
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for the schedule that does not know the law

* An attempt that ends after one token: only the phase `0` is paid, and the sum is `1`.
* An attempt that ends after one token with probability `1/2` and never otherwise: the first
  terms of the series are `1`, `2` and `3/4`, and with the cutoff `1`, `c = 2` and the bound on the
  sum is `256`.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.UniversalRestartTests

open Finset Cslib.MachineLearning.VerifiableRewards.UniversalRestart

-- The attempt ends after one token.
private noncomputable def sure (t : ℕ) : ℝ := if t = 1 then 1 else 0

private lemma sure_reach (n : ℕ) : reachPhase sure (n + 1) = 0 := by
  rw [reachPhase, prod_range_succ']
  norm_num [phaseFail, RestartAfterCutoff.cdf, sure]

example : ∑' n, phaseCost sure n = 1 := by
  rw [tsum_eq_single 0 fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [phaseCost, sure_reach, zero_mul]]
  norm_num [phaseCost, reachPhase]

-- The attempt ends after one token with probability `1/2` and never otherwise.
private noncomputable def half (t : ℕ) : ℝ := if t = 1 then 1 / 2 else 0

example : phaseCost half 0 = 1 ∧ phaseCost half 1 = 2 ∧ phaseCost half 2 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [phaseCost, reachPhase, phaseFail, RestartAfterCutoff.cdf, half, prod_range_succ]

example : Summable (phaseCost half) ∧ ∑' n, phaseCost half n ≤ 256 := by
  have h1 : cdf half 1 = 1 / 2 := by simp [RestartAfterCutoff.cdf, half]
  have hmass : ∀ L, cdf half L ≤ 1 := fun L ↦ by
    simp only [RestartAfterCutoff.cdf, half]
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  obtain ⟨hs, hb⟩ := universal_restart (p := half) (L := 1)
    (fun t _ ↦ by rw [half]; split_ifs <;> norm_num) hmass (by rw [h1]; norm_num)
  refine ⟨hs, hb.trans (le_of_eq ?_)⟩
  rw [h1, show ((1 : ℕ) : ℝ) / (1 / 2) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  norm_num

end Cslib.MachineLearning.VerifiableRewards.UniversalRestartTests
