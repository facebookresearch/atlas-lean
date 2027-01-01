/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.GameTree.PrincipalVariationSearch
import Mathlib.Order.Fin.Basic
import Mathlib.Order.SuccPred.Fin

/-!
# Tests for principal variation search

Values lie in `Fin 10`, the maximizer moves at the root, and both searches use the full window.

* On the tree with a leaf 5 and a minimizer's node over the maximizer's nodes $[7, 8]$ and
  $[2, 1]$, principal variation search evaluates fewer leaves than alpha-beta pruning: 4 against
  5. Inside the null window $[5, 6]$ the node $[7, 8]$ is cut after 7 and the node $[2, 1]$ fails
  low. Both return the minimax value 5.
* On the tree with a leaf 5 and a minimizer's node over the maximizer's node $[7, 8]$ and the
  leaf 9, it evaluates more leaves: 7 against 4, more than the 4 leaves of the tree. The null
  window fails high, so the minimizer's node is searched again, and inside that second search the
  leaf 8 is searched twice. Both return the minimax value 8.
* With the full window the result is the minimax value on every tree.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTree.PrincipalVariationSearch

open Cslib.Algorithms.Lean.AlphaBeta

-- A tree on which principal variation search evaluates fewer leaves than alpha-beta pruning.
private def fewer : GameTree (Fin 10) :=
  .node [.leaf 5, .node [.node [.leaf 7, .leaf 8], .node [.leaf 2, .leaf 1]]]

-- A tree on which principal variation search evaluates more leaves than alpha-beta pruning.
private def more : GameTree (Fin 10) :=
  .node [.leaf 5, .node [.node [.leaf 7, .leaf 8], .leaf 9]]

-- Four leaves against five, and the same value 5.
example : (pvs true ⊥ ⊤ fewer).time = 4 ∧ (alphaBeta true ⊥ ⊤ fewer).time = 5 ∧
    (pvs true ⊥ ⊤ fewer).ret = 5 ∧ (alphaBeta true ⊥ ⊤ fewer).ret = 5 ∧
    minimax true fewer = 5 := by
  decide

-- Seven leaves against 4, more than the tree has, and the same value 8.
example : (pvs true ⊥ ⊤ more).time = 7 ∧ (alphaBeta true ⊥ ⊤ more).time = 4 ∧
    leaves more = 4 ∧ (pvs true ⊥ ⊤ more).ret = 8 ∧ (alphaBeta true ⊥ ⊤ more).ret = 8 ∧
    minimax true more = 8 := by
  decide

-- With the full window the result is the minimax value.
example (p : Bool) (t : GameTree (Fin 10)) : (pvs p ⊥ ⊤ t).ret = minimax p t :=
  pvs_bot_top p t

end CSLibExtTest.Algorithms.Lean.GameTree.PrincipalVariationSearch
