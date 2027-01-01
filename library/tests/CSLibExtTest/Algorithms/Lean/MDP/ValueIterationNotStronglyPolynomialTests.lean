/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ValueIterationNotStronglyPolynomial
import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for value iteration is not strongly polynomial

The process with `γ = 1/2` and `N = 2`: from state `0`, action `0` moves with reward `0` to state
`2`, which pays `1` per step, and action `1` moves with reward `3/4` to state `1`, which pays `0`.
Value iteration from `0` gives `V_1 = (3/4, 0, 1)` and `V_3 = (3/4, 0, 7/4)`: at state `0` the
action values for `V_1` are `1/2` and `3/4` (action `1` is greedy, not optimal), and for `V_3` they
are `7/8` and `3/4` (action `0` is greedy and optimal). Policy iteration, in contrast, stops after
at most `2 ^ 3` steps.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.ValueIterationNotStronglyPolynomial

/-- The process with `γ = 1/2` and `N = 2`. -/
noncomputable def fh : MDP (Fin 3) (Fin 2) ℝ :=
  ⟨fun s a => if s = 0 then (if a = 1 then 3 / 4 else 0) else if s = 2 then 1 else 0,
    fun s a y => if s = 0 then
      (if a = 1 then (if y = 1 then 1 else 0) else (if y = 2 then 1 else 0))
      else if y = s then 1 else 0⟩

theorem fh_stochastic : fh.Stochastic :=
  ⟨fun s a y => by simp only [fh]; split_ifs <;> norm_num,
    fun s a => by fin_cases s <;> fin_cases a <;> simp [fh]⟩

theorem sup'_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _)))

theorem V_one : valueIteration fh (1 / 2) 1 0 = ![3 / 4, 0, 1] := by
  funext s
  simp only [valueIteration, Function.iterate_one]
  change univ.sup' univ_nonempty _ = _
  rw [sup'_two]
  fin_cases s <;> norm_num [qValue, fh]

theorem V_two : valueIteration fh (1 / 2) 2 0 = ![3 / 4, 0, 3 / 2] := by
  have e : valueIteration fh (1 / 2) 2 0 = bellman fh (1 / 2) (valueIteration fh (1 / 2) 1 0) :=
    Function.iterate_succ_apply' _ _ _
  rw [e, V_one]
  funext s
  change univ.sup' univ_nonempty _ = _
  rw [sup'_two]
  fin_cases s <;> norm_num [qValue, fh, Fin.sum_univ_three]

theorem V_three : valueIteration fh (1 / 2) 3 0 = ![3 / 4, 0, 7 / 4] := by
  have e : valueIteration fh (1 / 2) 3 0 = bellman fh (1 / 2) (valueIteration fh (1 / 2) 2 0) :=
    Function.iterate_succ_apply' _ _ _
  rw [e, V_two]
  funext s
  change univ.sup' univ_nonempty _ = _
  rw [sup'_two]
  fin_cases s <;> norm_num [qValue, fh, Fin.sum_univ_three]

/-- After one step the bet on state `1` looks better at state `0`; after three steps the move to
state `2` does. -/
example : qValue fh (1 / 2) (valueIteration fh (1 / 2) 1 0) 0 0 = 1 / 2 ∧
    qValue fh (1 / 2) (valueIteration fh (1 / 2) 1 0) 0 1 = 3 / 4 ∧
    qValue fh (1 / 2) (valueIteration fh (1 / 2) 3 0) 0 0 = 7 / 8 ∧
    qValue fh (1 / 2) (valueIteration fh (1 / 2) 3 0) 0 1 = 3 / 4 := by
  rw [V_one, V_three]
  norm_num [qValue, fh, Fin.sum_univ_three]

/-- The theorem with `γ = 1/2` and `N = 2`: some process has a greedy policy for `V_1` that is not
optimal. -/
example : ∃ (M : MDP (Fin 3) (Fin 2) ℝ) (hM : M.Stochastic) (σ : Fin 3 → Fin 2),
    (∀ s, qValue M (1 / 2) (valueIteration M (1 / 2) 1 0) s (σ s) =
      bellman M (1 / 2) (valueIteration M (1 / 2) 1 0) s) ∧
    policyValue M (1 / 2) hM (by norm_num) (by norm_num) σ ≠
      optimalValue M (1 / 2) hM (by norm_num) (by norm_num) := by
  obtain ⟨M, hM, -, -, h, -⟩ := valueIteration_greedy_not_optimal (γ := 1 / 2) (by norm_num)
    (by norm_num) 2
  exact ⟨M, hM, greedy M (1 / 2) (valueIteration M (1 / 2) 1 0), fun s => qValue_greedy _ s,
    h 1 (by norm_num) _ fun s => qValue_greedy _ s⟩

/-- Policy iteration on the same process is optimal after `2 ^ 3` steps, a bound that depends
only on the numbers of states and actions. -/
example (π : Fin 3 → Fin 2) :
    policyValue fh (1 / 2) fh_stochastic (by norm_num) (by norm_num)
        (policyIteration (γ := 1 / 2) fh_stochastic (by norm_num) (by norm_num)
          (Fintype.card (Fin 3 → Fin 2)) π) =
      optimalValue fh (1 / 2) fh_stochastic (by norm_num) (by norm_num) :=
  policyValue_policyIteration fh_stochastic _ _ π

end CSLibExtTest.Algorithms.Lean.MDP.ValueIterationNotStronglyPolynomial
