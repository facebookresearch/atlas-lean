/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Search.PeakOfUnimodalList
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the peak of a unimodal list

* One setting and one evaluation.
* `4` settings: three evaluations are enough, and they are not enough for five settings.
* The largest numbers of settings for `1, …, 9` evaluations: `1, 2, 4, 7, 12, 20, 33, 54, 88`;
  `88` settings need `9` evaluations.
* An explicit strategy with three evaluations on 4 settings, run on a list with its peak inside
  and on an increasing list, whose peak is the last setting.
* With plateaus, one evaluation on three settings fails for some list.
* No evaluation is needed for one setting.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.Search.PeakOfUnimodalList

namespace CSLibExtTest.Algorithms.Lean.Search.PeakOfUnimodalList

/-- **One setting.** For $N = 1$ setting, some strategy with one evaluation returns the peak of
every strictly unimodal list. -/
theorem one_setting :
    ∃ S : Strategy 1 1, ∀ (f : Fin 1 → ℝ) (p : Fin 1), IsPeak f p → result S f = p :=
  enough (n := 1) (N := 1) le_rfl (by decide)

/-- **Three evaluations for $4$ settings but not $5$.** Some strategy with three evaluations
returns the peak of every strictly unimodal list of $4$ values, and no strategy with three
evaluations does so for $5$ values. -/
theorem cap_for_three_evaluations :
    (∃ S : Strategy 4 3, ∀ (f : Fin 4 → ℝ) (p : Fin 4), IsPeak f p → result S f = p) ∧
      ¬ ∃ S : Strategy 5 3, ∀ (f : Fin 5 → ℝ) (p : Fin 5), IsPeak f p → result S f = p := by
  refine ⟨enough (n := 3) (N := 4) (by norm_num) (by decide), fun h => ?_⟩
  have := (enough_iff (n := 3) (N := 5) (by norm_num) (by norm_num)).1 h
  revert this
  decide

/-- **Largest numbers of settings.** For $n = 1, \dots, 9$ evaluations the numbers
$F_{n+2} - 1$, with $F$ the Fibonacci numbers, are $1, 2, 4, 7, 12, 20, 33, 54, 88$. Nine
evaluations return the peak of every strictly unimodal list of $88$ values, and eight do not. -/
theorem settings_table :
    (List.range 9).map (fun k => Nat.fib (k + 3) - 1) = [1, 2, 4, 7, 12, 20, 33, 54, 88] ∧
      (∃ S : Strategy 88 9, ∀ (f : Fin 88 → ℝ) (p : Fin 88), IsPeak f p → result S f = p) ∧
      ¬ ∃ S : Strategy 88 8, ∀ (f : Fin 88 → ℝ) (p : Fin 88), IsPeak f p → result S f = p := by
  refine ⟨by decide, enough (n := 9) (N := 88) (by norm_num) (by decide), fun h => ?_⟩
  have := (enough_iff (n := 8) (N := 88) (by norm_num) (by norm_num)).1 h
  revert this
  decide

-- An explicit strategy with three evaluations on 4 settings: evaluate `1` and `2`, then `0`
-- or `3`.
@[nolint docBlame]
noncomputable def explicitStrategy : Strategy 4 3 :=
  .eval 1 fun v1 => .eval 2 fun v2 =>
    if v2 ≤ v1 then .eval 0 fun v0 => if v0 ≤ v1 then .answer 1 else .answer 0
    else .eval 3 fun v3 => if v3 ≤ v2 then .answer 2 else .answer 3

/-- **An explicit strategy on two lists.** The strategy that evaluates the settings $1$ and $2$
and then $0$ or $3$ returns the peak $1$ of the list $(1, 3, 2, 0)$ and the peak $3$ of the
increasing list $(0, 1, 2, 3)$. -/
theorem explicit_strategy_runs :
    IsPeak (![1, 3, 2, 0] : Fin 4 → ℝ) 1 ∧
      result explicitStrategy (![1, 3, 2, 0] : Fin 4 → ℝ) = 1 ∧
      IsPeak (![0, 1, 2, 3] : Fin 4 → ℝ) 3 ∧
      result explicitStrategy (![0, 1, 2, 3] : Fin 4 → ℝ) = 3 := by
  refine ⟨⟨fun i j hij hj => ?_, fun i j hi hij => ?_⟩, ?_, ⟨fun i j hij hj => ?_,
    fun i j hi hij => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def, Fin.le_def] at *
  · fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def, Fin.le_def] at *
  · norm_num [explicitStrategy, result]
  · fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def, Fin.le_def] at *
  · fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def, Fin.le_def] at *
  · norm_num [explicitStrategy, result]

/-- **Plateaus on three settings.** For every strategy with one evaluation on $3$ settings there
is a setting $v$ such that the list equal to $1$ at $v$ and $0$ elsewhere, which is nondecreasing
and then nonincreasing, makes the strategy return a setting other than its maximum $v$. -/
theorem plateaus_three (S : Strategy 3 1) :
    ∃ v : Fin 3, MathlibExt.Combinatorics.Sequences.Unimodal.IsUnimodal
        (fun k => if k = v.val then 1 else 0) 2 ∧
      result S (fun k => if k = v then 1 else 0) ≠ v :=
  plateaus le_rfl S

/-- **One setting needs no evaluation.** For $N = 1$ setting, the strategy without evaluation that
answers $0$ returns the peak of every strictly unimodal list. -/
theorem one_setting_no_evaluation (f : Fin 1 → ℝ) (p : Fin 1) (_ : IsPeak f p) :
    result (Strategy.answer 0 : Strategy 1 0) f = p :=
  Subsingleton.elim _ _

end CSLibExtTest.Algorithms.Lean.Search.PeakOfUnimodalList
