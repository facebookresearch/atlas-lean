/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.AStarTieBreaking
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for ties in A\* tree search on the monotone grid from $(k, k)$ with the exact heuristic

The examples evaluate the least cost from a point of the monotone grid, the numbers of removals
$\binom{2k + 2}{k + 1} - \binom{2k}{k}$ and $2k + 1$ of the two searches for $k = 0$, $k = 3$ and
$k = 10$, the outcome of both searches from $(3, 3)$ with one removal fewer than they need, and the
plan of cost $6$ that A\* tree search with ties broken by insertion order returns from $(3, 3)$. No
example assumes a hypothesis.
-/

open scoped NNReal ENNReal

namespace Cslib.Planning.AStarTieBreaking

open Cslib.Planning.DeterministicSearch

/-- On the monotone grid from $(5, 5)$, the least cost from $(3, 1)$ to the origin is $4$. -/
example : (monotoneGrid 5).optimalCost (3, 1) = 4 := by
  rw [optimalCost_monotoneGrid]
  norm_num

/-- For $k = 0$, the numbers of removals $\binom{2k + 2}{k + 1} - \binom{2k}{k}$ and $2k + 1$ are
both $1$. -/
example : Nat.choose (2 * 0 + 2) (0 + 1) - Nat.choose (2 * 0) 0 = 1 ∧ 2 * 0 + 1 = 1 := by
  decide

/-- For $k = 3$, the numbers of removals $\binom{2k + 2}{k + 1} - \binom{2k}{k}$ and $2k + 1$ are
$50$ and $7$. -/
example : Nat.choose (2 * 3 + 2) (3 + 1) - Nat.choose (2 * 3) 3 = 50 ∧ 2 * 3 + 1 = 7 := by
  decide

/-- For $k = 10$, the numbers of removals $\binom{2k + 2}{k + 1} - \binom{2k}{k}$ and $2k + 1$
are $520676$ and $21$. -/
example : Nat.choose (2 * 10 + 2) (10 + 1) - Nat.choose (2 * 10) 10 = 520676 ∧
    2 * 10 + 1 = 21 := by
  refine ⟨?_, by norm_num⟩
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num),
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  norm_num [Nat.factorial]

/-- On the monotone grid from $(3, 3)$ with the exact heuristic, A\* tree search with ties broken
by insertion order has spent an allowance of $49$ removals with a nonempty frontier, and so has the
search that breaks ties toward the larger cost, and then by insertion order, an allowance of $6$. -/
example : aStarTree (monotoneGrid 3) (fun s => ((s.1 + s.2 : ℕ) : ℝ≥0)) 49 = .exhausted ∧
    bestFirst (monotoneGrid 3)
      (fun s _ g => toLex (g + ((s.1 + s.2 : ℕ) : ℝ≥0), OrderDual.toDual g)) .tree 6 =
        .exhausted := by
  refine ⟨(aStarTree_monotoneGrid 3).1 49 (by decide),
    (bestFirst_deeper_monotoneGrid 3).1 6 (by norm_num)⟩

/-- On the monotone grid from $(3, 3)$ with the exact heuristic, A\* tree search with ties broken
by insertion order returns one plan of cost $6$ for every allowance of at least $50$ removals. -/
example : ∃ sol : (monotoneGrid 3).Solution (monotoneGrid 3).initial, sol.1.cost = 6 ∧
    ∀ fuel ≥ 50,
      aStarTree (monotoneGrid 3) (fun s => ((s.1 + s.2 : ℕ) : ℝ≥0)) fuel =
        .success sol.1 sol.1.cost := by
  obtain ⟨-, sol, hsol, h⟩ := aStarTree_monotoneGrid 3
  refine ⟨sol, ?_, fun fuel hfuel => h fuel (le_trans (by decide) hfuel)⟩
  have hopt : (monotoneGrid 3).optimalCost (monotoneGrid 3).initial = 6 := by
    rw [show (monotoneGrid 3).initial = (3, 3) from rfl, optimalCost_monotoneGrid]
    norm_num
  rw [hopt] at hsol
  exact_mod_cast hsol

end Cslib.Planning.AStarTieBreaking
