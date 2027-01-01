/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ActionDelay
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for acting with a delay

* With no delay, the delayed process has the optimal value of the original process.
* The example with `γ = 1/2`: `V* = 2`, the value with one step of delay is `3/2` when the pending
  action names the state and `1/2` otherwise, and the loss against the prediction bound is `1/2`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ActionDelayTests

open Finset Cslib.Algorithms.Lean.MarkovDecision.ActionDelay

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]

-- With no delay, the value is that of the original process.
example (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S)
    (u : Fin 0 → A) :
    optimalValue (delayed M 0) γ (delayed_stochastic hM 0) hγ0 hγ1 (s, u) =
      optimalValue M γ hM hγ0 hγ1 s :=
  (delayed_value_le hM hγ0 hγ1).1 s u

-- The example with `γ = 1/2`.
example : ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic),
    (∀ s, optimalValue M (1 / 2) hM (by norm_num) (by norm_num) s = 2) ∧
    optimalValue (delayed M 1) (1 / 2) (delayed_stochastic hM 1) (by norm_num) (by norm_num)
      (true, fun _ => true) = 3 / 2 ∧
    optimalValue (delayed M 1) (1 / 2) (delayed_stochastic hM 1) (by norm_num) (by norm_num)
      (true, fun _ => false) = 1 / 2 ∧
    decidedReward M (1 / 2) 1 true (fun _ => true) + (1 / 2) ^ 1 *
        ∑ y, predictedLaw M 1 true (fun _ => true) y *
          optimalValue M (1 / 2) hM (by norm_num) (by norm_num) y -
      optimalValue (delayed M 1) (1 / 2) (delayed_stochastic hM 1) (by norm_num) (by norm_num)
        (true, fun _ => true) = 1 / 2 := by
  obtain ⟨M, hM, -, -, hV, h⟩ := exists_delay_loss (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨M, hM, fun s => by rw [hV]; norm_num, ?_, ?_, ?_⟩
  · rw [(h true _).1]
    norm_num
  · rw [(h true _).1]
    norm_num
  · rw [(h true _).2.1]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.ActionDelayTests
