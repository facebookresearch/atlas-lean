/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.AlphaBetaWindow
public import Mathlib.Order.Fin.Basic

/-!
# Tests for the cost of alpha-beta pruning on nested windows

* Every window `[a', b']` with `a' ≤ b'` costs no more than the full window `[⊥, ⊤]`.
* A two-ply tree with values in `Fin 10`: the full window evaluates three leaves and the narrow
  window `[6, 7]` two, so the inequality can be strict.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

-- Every window costs no more than the full window.
example {α : Type} [LinearOrder α] [BoundedOrder α] (p : Bool) (t : GameTree α) {a' b' : α}
    (h : a' ≤ b') : (alphaBeta p a' b' t).time ≤ (alphaBeta p ⊥ ⊤ t).time :=
  alphaBeta_time_le_alphaBeta_time p ⊥ a' b' ⊤ t bot_le h le_top

/-- A maximizer's two-ply tree: the minimizer's first position has leaves `5` and `6`, the second
leaves `2` and `9`. -/
private def twoPly : GameTree (Fin 10) :=
  .node [.node [.leaf 5, .leaf 6], .node [.leaf 2, .leaf 9]]

-- The full window evaluates three leaves: the second position is cut after its leaf `2`.
example : (alphaBeta true ⊥ ⊤ twoPly).time = 3 := by decide

-- The window `[6, 7]` evaluates two leaves: both positions are cut after their first leaf.
example : (alphaBeta true 6 7 twoPly).time = 2 := by decide

-- The theorem on this tree, for the windows `[6, 7]` inside `[0, 9]`.
example : (alphaBeta true 6 7 twoPly).time ≤ (alphaBeta true 0 9 twoPly).time :=
  alphaBeta_time_le_alphaBeta_time true 0 6 7 9 twoPly (by decide) (by decide) (by decide)

end Cslib.Algorithms.Lean.AlphaBeta
