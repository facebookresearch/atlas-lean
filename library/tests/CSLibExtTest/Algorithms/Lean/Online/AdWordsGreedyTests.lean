/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.AdWordsGreedy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for Greedy on AdWords

* Two bidders with unit budgets receive the query with bids `(1, 1)` and then the query with bids
  `(1, 0)`. The policy that always proposes bidder `0` is greedy on this input: it collects `1` on
  the first query and the second query pays nothing to either bidder. Its revenue is `1`, while
  assigning the first query to bidder `1` and the second to bidder `0` earns `2` offline. So
  `greedy_half_competitive` applies, and its bound holds with equality: the factor `1/2` cannot be
  improved.
-/

open Cslib.Algorithms.Lean.Online.AdWords

namespace CSLibExtTest.Algorithms.Lean.Online.AdWordsGreedyTests

/-- Two bidders with unit budgets; query `0` bids `1` for both bidders and query `1` bids `1` for
bidder `0` only. -/
noncomputable def tight : Instance 2 2 where
  budget := fun _ => 1
  budget_pos := fun _ => one_pos
  bid := ![![1, 1], ![1, 0]]
  bid_nonneg := by
    intro t j
    fin_cases t <;> fin_cases j <;> norm_num

/-- The policy that always proposes bidder `0`. -/
def alwaysFirst : List (Fin 2 → ℝ) → Option (Fin 2) := fun _ => some 0

theorem ofFn_tight_bid : List.ofFn tight.bid = [![1, 1], ![1, 0]] := by
  simp [List.ofFn_succ, tight]

theorem run_nil_tight :
    run .truncated alwaysFirst tight.budget [] = ⟨fun _ => 1, 0, []⟩ := by
  rw [run_nil]
  rfl

theorem run_first_tight :
    run .truncated alwaysFirst tight.budget [![1, 1]] =
      ⟨Function.update (fun _ => 1) 0 0, 1, [some 0]⟩ := by
  rw [show ([![1, 1]] : List (Fin 2 → ℝ)) = [] ++ [![1, 1]] from rfl, run_append_singleton,
    run_nil_tight, alwaysFirst, Ledger.step_of_accepted _ _ _ _ (Or.inl rfl)]
  norm_num

theorem run_tight :
    run .truncated alwaysFirst tight.budget [![1, 1], ![1, 0]] =
      ⟨Function.update (fun _ => 1) 0 0, 1, [some 0, some 0]⟩ := by
  rw [show ([![1, 1], ![1, 0]] : List (Fin 2 → ℝ)) = [![1, 1]] ++ [![1, 0]] from rfl,
    run_append_singleton, run_first_tight, alwaysFirst,
    Ledger.step_of_accepted _ _ _ _ (Or.inl rfl)]
  norm_num

/-- Always proposing bidder `0` is greedy on this input. -/
theorem alwaysFirst_greedy : ∀ rows row rest,
    rows ++ row :: rest = List.ofFn tight.bid → ∀ j,
      min (row j) ((run .truncated alwaysFirst tight.budget rows).remaining j) ≤
        (run .truncated alwaysFirst tight.budget (rows ++ [row])).revenue -
          (run .truncated alwaysFirst tight.budget rows).revenue := by
  intro rows row rest h j
  rw [ofFn_tight_bid] at h
  rcases rows with _ | ⟨x, _ | ⟨y, rows⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [List.nil_append, run_nil_tight,
      show ([![1, 1]] : List (Fin 2 → ℝ)) = [![1, 1]] from rfl, run_first_tight]
    fin_cases j <;> norm_num
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rw [show ([![1, 1]] : List (Fin 2 → ℝ)) ++ [![1, 0]] = [![1, 1], ![1, 0]] from rfl,
      run_tight, run_first_tight]
    fin_cases j <;> norm_num [Function.update_apply]
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, -, h⟩ := h
    simp at h

theorem revenue_alwaysFirst :
    (run .truncated alwaysFirst tight.budget (List.ofFn tight.bid)).revenue = 1 := by
  rw [ofFn_tight_bid, run_tight]

/-- The offline assignment of query `1` to bidder `0` and query `0` to bidder `1`. -/
def offline : Fin 2 → Finset (Fin 2) := ![{1}, {0}]

theorem offline_disjoint : Pairwise (Function.onFun Disjoint offline) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [offline, Function.onFun]

theorem offline_value :
    ∑ j, min (tight.budget j) (∑ t ∈ offline j, tight.bid t j) = 2 := by
  simp [offline, tight, Fin.sum_univ_two]
  norm_num

/-- Greedy's bound applies to this input, and holds with equality. -/
example : (∑ j, min (tight.budget j) (∑ t ∈ offline j, tight.bid t j)) / 2 ≤
    (run .truncated alwaysFirst tight.budget (List.ofFn tight.bid)).revenue :=
  greedy_half_competitive tight (fun t j => by fin_cases t <;> fin_cases j <;> norm_num [tight])
    alwaysFirst alwaysFirst_greedy offline offline_disjoint

example : (∑ j, min (tight.budget j) (∑ t ∈ offline j, tight.bid t j)) / 2 =
    (run .truncated alwaysFirst tight.budget (List.ofFn tight.bid)).revenue := by
  rw [offline_value, revenue_alwaysFirst]
  norm_num

end CSLibExtTest.Algorithms.Lean.Online.AdWordsGreedyTests
