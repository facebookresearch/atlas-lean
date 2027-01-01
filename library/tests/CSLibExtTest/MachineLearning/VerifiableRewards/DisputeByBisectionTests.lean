/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.DisputeByBisection
import Mathlib.Tactic

/-!
# Tests for a dispute by bisection

The computation counts: the step is `n ↦ n + 1` on the natural numbers, the start is `0`, so the
true state after `i` steps is `i`; there are `H = 4` steps and `⌈log₂ 4⌉ = 2` questions.

* `false_claim_liar`, `false_claim_constant`: the false claim `5` against the critic that answers
  truthfully, with a solver that claims one more than the true state at every question and with
  a solver that always claims `100`: after two questions the interval is `[0, 1]` and the final
  check fails; the final records are computed explicitly.
* `true_claim_wrong`, `true_claim_right`: the true claim `4` with the solver that claims the true
  states, against a critic that always answers "wrong" and one that always answers "right": the
  final check passes.
* `one_step`: for `H = 1` no question is asked, and the judge checks the claim directly.
-/

open Cslib.MachineLearning.VerifiableRewards.DisputeByBisection

namespace CSLibExtTest.MachineLearning.VerifiableRewards.DisputeByBisection

-- The step of the computation.
def succ : ℕ → ℕ := fun n => n + 1

theorem succ_iterate (k : ℕ) : succ^[k] 0 = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem clog_four : Nat.clog 2 4 = 2 := by
  rw [show 4 = 2 ^ 2 by norm_num, Nat.clog_pow 2 2 (by norm_num)]

-- The critic that answers truthfully.
def honestCritic : Dispute ℕ → ℕ → Bool := fun d c' => decide (c' = (d.lo + d.hi) / 2)

theorem honestCritic_spec (d : Dispute ℕ) (c' : ℕ) :
    honestCritic d c' = true ↔ c' = succ^[(d.lo + d.hi) / 2] 0 := by
  rw [succ_iterate, honestCritic, decide_eq_true_iff]

-- The solver that claims the true states.
def honestSolver : Dispute ℕ → ℕ := fun d => (d.lo + d.hi) / 2

theorem honestSolver_spec (d : Dispute ℕ) : honestSolver d = succ^[(d.lo + d.hi) / 2] 0 := by
  rw [succ_iterate, honestSolver]

/-! ### A false claim -/

-- A solver that claims one more than the true state.
def liar : Dispute ℕ → ℕ := fun d => (d.lo + d.hi) / 2 + 1

theorem false_claim_liar :
    succ (play liar honestCritic 0 5 4 2).clo ≠ (play liar honestCritic 0 5 4 2).chi ∧
      (play liar honestCritic 0 5 4 2).lo = 0 ∧ (play liar honestCritic 0 5 4 2).hi = 1 ∧
      (play liar honestCritic 0 5 4 2).clo = 0 ∧ (play liar honestCritic 0 5 4 2).chi = 2 := by
  refine ⟨dispute_false_claim succ 0 5 (by norm_num) (by rw [succ_iterate]; norm_num) liar
    honestCritic honestCritic_spec 2 (by rw [clog_four]), ?_, ?_, ?_, ?_⟩ <;> decide

theorem false_claim_constant :
    succ (play (fun _ => 100) honestCritic 0 5 4 2).clo ≠
        (play (fun _ => 100) honestCritic 0 5 4 2).chi ∧
      (play (fun _ => 100) honestCritic 0 5 4 2).lo = 0 ∧
      (play (fun _ => 100) honestCritic 0 5 4 2).hi = 1 ∧
      (play (fun _ => 100) honestCritic 0 5 4 2).chi = 100 := by
  refine ⟨dispute_false_claim succ 0 5 (by norm_num) (by rw [succ_iterate]; norm_num) _
    honestCritic honestCritic_spec 2 (by rw [clog_four]), ?_, ?_, ?_⟩ <;> decide

/-! ### A true claim -/

theorem true_claim_wrong :
    succ (play honestSolver (fun _ _ => false) 0 4 4 2).clo =
        (play honestSolver (fun _ _ => false) 0 4 4 2).chi ∧
      (play honestSolver (fun _ _ => false) 0 4 4 2).hi = 1 :=
  ⟨dispute_true_claim succ 0 4 (by norm_num) (by rw [succ_iterate]) honestSolver _
    honestSolver_spec 2 (by rw [clog_four]), by decide⟩

theorem true_claim_right :
    succ (play honestSolver (fun _ _ => true) 0 4 4 2).clo =
        (play honestSolver (fun _ _ => true) 0 4 4 2).chi ∧
      (play honestSolver (fun _ _ => true) 0 4 4 2).lo = 3 :=
  ⟨dispute_true_claim succ 0 4 (by norm_num) (by rw [succ_iterate]) honestSolver _
    honestSolver_spec 2 (by rw [clog_four]), by decide⟩

/-! ### One step -/

theorem one_step (σ : Dispute ℕ → ℕ) (κ : Dispute ℕ → ℕ → Bool) (c : ℕ) :
    (play σ κ 0 c 1 0).lo + 1 = (play σ κ 0 c 1 0).hi ∧
      (play σ κ 0 c 1 0).hist.length = 0 ∧
      (succ (play σ κ 0 c 1 0).clo = (play σ κ 0 c 1 0).chi ↔ c = 1) := by
  have h := dispute_rounds σ κ 0 c (H := 1) le_rfl 0 (by simp)
  refine ⟨h.1, rfl, ?_⟩
  change succ 0 = c ↔ c = 1
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.DisputeByBisection
