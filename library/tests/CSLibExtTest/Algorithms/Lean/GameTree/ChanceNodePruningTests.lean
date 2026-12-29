/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.GameTree.ChanceNodePruning
import Mathlib.Tactic.NormNum

/-!
# Tests for pruning at chance nodes

* With bounds $[0, 1]$ and window $(0, 1)$, a max node over the leaf $3/5$ followed by a fair coin
  with leaves $0$ then $1$: the value $3/5$ after reading $2$ of the $3$ leaves.
* The same ordered coin alone, with bounds $[0, 1]$ and window $(3/5, 1)$: the search returns the
  upper bound $1/2$ of its value $1/2$ after one leaf.
* With bounds $[0, 1]$ and window $(0, 1)$, a min node over the leaf $2/5$ followed by a fair coin
  with leaves $1$ then $0$: the value $2/5$ after reading $2$ leaves.
* A single leaf: the search returns it, with any window.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTree.ChanceNodePruning

open Cslib.Algorithms.Lean.GameTree Cslib.Algorithms.Lean.GameTree.ChanceNodePruning

/-- **A max node over the leaf $3/5$ followed by a fair coin with leaves $0$ then $1$ has the value
$3/5$, which the search with leaf bounds $[0, 1]$ and window $(0, 1)$ returns after reading $2$ of
its $3$ leaves.** -/
theorem max_over_coin :
    star1 0 1 (.maxNode [.leaf (3 / 5), .chanceNode [(1 / 2, .leaf 0), (1 / 2, .leaf 1)]]) 0 1 =
      (3 / 5, 2) :=
  star1_example.2.2.1

/-- **A fair coin with leaves $0$ then $1$, searched with leaf bounds $[0, 1]$ and window $(3/5,
1)$, returns $1/2$ after one leaf: an upper bound of its value $1/2$, below the lower end
$3/5$.** -/
theorem coin_upper_bound :
    star1 0 1 (.chanceNode [(1 / 2, .leaf 0), (1 / 2, .leaf 1)]) (3 / 5) 1 = (1 / 2, 1) ∧
      expectimax (.chanceNode [(1 / 2, .leaf 0), (1 / 2, .leaf 1)]) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · simp only [star1, star1Chance]
    norm_num
  · simp only [expectimax_chanceNode, expectimaxChance, expectimax_leaf]
    norm_num

/-- **A min node over the leaf $2/5$ followed by a fair coin with leaves $1$ then $0$ has the value
$2/5$, which the search with leaf bounds $[0, 1]$ and window $(0, 1)$ returns after reading $2$
leaves.** -/
theorem min_over_coin :
    star1 0 1 (.minNode [.leaf (2 / 5), .chanceNode [(1 / 2, .leaf 1), (1 / 2, .leaf 0)]]) 0 1 =
      (2 / 5, 2) ∧
    expectimax (.minNode [.leaf (2 / 5), .chanceNode [(1 / 2, .leaf 1), (1 / 2, .leaf 0)]]) =
      2 / 5 := by
  refine ⟨?_, ?_⟩
  · simp only [star1, star1Min, star1MinFrom, star1Chance]
    norm_num
  · simp only [expectimax_minNode, expectimaxMin, expectimax_leaf, expectimax_chanceNode,
      expectimaxChance]
    norm_num

/-- **A single leaf $u$ is returned by the search with every window, after reading one leaf.** -/
theorem single_leaf (L U u α β : ℝ) : star1 L U (.leaf u) α β = (u, 1) := rfl

end CSLibExtTest.Algorithms.Lean.GameTree.ChanceNodePruning
