/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.GameTree.ValueBisection
import Mathlib.Order.Fin.Basic

/-!
# Tests for value bisection

Values lie in `Fin 10`, so $\bot = 0$ and $\top = 9$, the maximizer moves at the root, and the
counts are computed by `decide`.

* On the tree $[[1, 5, 2], [2, 5, 2], [5, 5, 5]]$, a maximizer's node over minimizer's nodes,
  bisection evaluates fewer leaves than alpha-beta pruning with the full window: it has $5$
  candidates $0 < 1 < 2 < 5 < 9$, runs $2$ searches and evaluates $8$ leaves, against $9$. Both
  return the minimax value $5$.
* On the tree $[5, [[7, 8], [2, 1]]]$ it evaluates more leaves: $7$ candidates, $3$ searches and
  $6$ leaves, against $5$ for alpha-beta pruning with the full window, which evaluates every leaf
  of the tree. Both return the minimax value $5$.
* The lists of candidates of both trees, and the general bounds on the first.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTree.ValueBisection

open Finset Cslib.Algorithms.Lean.AlphaBeta

-- A tree on which bisection evaluates fewer leaves than alpha-beta with the full window.
private def fewer : GameTree (Fin 10) :=
  .node [.node [.leaf 1, .leaf 5, .leaf 2], .node [.leaf 2, .leaf 5, .leaf 2],
    .node [.leaf 5, .leaf 5, .leaf 5]]

-- A tree on which bisection evaluates more leaves than alpha-beta with the full window.
private def more : GameTree (Fin 10) :=
  .node [.leaf 5, .node [.node [.leaf 7, .leaf 8], .node [.leaf 2, .leaf 1]]]

-- The candidates of the first tree, from the two lemmas on the list of candidates.
private theorem candidateList_fewer : candidateList fewer = [0, 1, 2, 5, 9] :=
  (sortedLT_candidateList fewer).pairwise.eq_of_mem_iff (by decide) fun x => by
    rw [mem_candidateList]
    revert x
    decide

-- The candidates of the second tree.
private theorem candidateList_more : candidateList more = [0, 1, 2, 5, 7, 8, 9] :=
  (sortedLT_candidateList more).pairwise.eq_of_mem_iff (by decide) fun x => by
    rw [mem_candidateList]
    revert x
    decide

-- Two searches and eight leaves against nine, and the value 5.
example : (valueBisection true fewer).ret = (5, 2) ∧ (valueBisection true fewer).time = 8 ∧
    (alphaBeta true ⊥ ⊤ fewer).time = 9 ∧ (alphaBeta true ⊥ ⊤ fewer).ret = 5 ∧
    minimax true fewer = 5 := by
  unfold valueBisection
  rw [candidateList_fewer]
  decide

-- Three searches and six leaves against five, every leaf of the tree, and the value 5.
example : (valueBisection true more).ret = (5, 3) ∧ (valueBisection true more).time = 6 ∧
    (alphaBeta true ⊥ ⊤ more).time = 5 ∧ leaves more = 5 ∧ (alphaBeta true ⊥ ⊤ more).ret = 5 ∧
    minimax true more = 5 := by
  unfold valueBisection
  rw [candidateList_more]
  decide

-- The general bounds: ⌈log₂ 5⌉ = 3 searches and 3 · 9 leaves on the first tree.
example : (valueBisection true fewer).ret.2 ≤ 3 ∧ (valueBisection true fewer).time ≤ 3 * 9 := by
  have h5 : (candidates fewer).card = 5 := by decide
  have hl : leaves fewer = 9 := by decide
  have h3 : Nat.clog 2 5 = 3 := by decide
  have h1 := valueBisection_searches_le true fewer
  have h2 := valueBisection_time_le true fewer
  rw [h5, h3] at h1
  rw [h5, h3, hl] at h2
  exact ⟨h1, h2⟩

-- The value on every tree with values in Fin 10.
example (p : Bool) (t : GameTree (Fin 10)) : (valueBisection p t).ret.1 = minimax p t :=
  valueBisection_value p t

end CSLibExtTest.Algorithms.Lean.GameTree.ValueBisection
