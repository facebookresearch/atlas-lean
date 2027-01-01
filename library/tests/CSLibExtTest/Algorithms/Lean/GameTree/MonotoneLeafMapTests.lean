/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.GameTree.MonotoneLeafMap
public import CSLibExt.Algorithms.Lean.GameTree.Expectimax
public import Mathlib.Order.Fin.Basic

/-!
Tests for `MonotoneLeafMap`:

* doubling the leaf values (strictly increasing) doubles alpha–beta's result and keeps its cost;
* the map to `0` is monotone but not strictly increasing, and it changes alpha–beta's cost;
* the condition `f ⊥ = ⊥` is needed for minimax: an empty maximizer node is worth `⊥`;
* expectimax does not commute with monotone maps: squaring the values of a nonnegative tree
  changes which move a max node prefers.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MonotoneLeafMapTest

open Cslib.Algorithms.Lean.AlphaBeta Cslib.Algorithms.Lean.GameTree

/-- The tree whose root has two leaf children, worth `1` and `2`. -/
private def twoLeaves : GameTree ℕ := .node [.leaf 1, .leaf 2]

/-- Doubling the leaf values: alpha–beta with the doubled window returns the doubled value. -/
example : alphaBeta true (2 * 0) (2 * 10) (twoLeaves.map (2 * ·)) =
    ⟨2 * (alphaBeta true 0 10 twoLeaves).ret, (alphaBeta true 0 10 twoLeaves).time⟩ :=
  alphaBeta_map_of_strictMono (fun _ _ h => by omega) true 0 10 twoLeaves

/-- Strictness is needed: on `twoLeaves` with the window `[0, 10]` alpha–beta evaluates both
leaves, while after mapping every value to `0` the window is `[0, 0]` and it stops after the first
leaf. -/
example : (alphaBeta true 0 10 twoLeaves).time = 2 ∧
    (alphaBeta true ((fun _ => 0) 0) ((fun _ => 0) 10)
      (twoLeaves.map (fun _ : ℕ => (0 : ℕ)))).time = 1 := by
  decide

/-- `f ⊥ = ⊥` is needed: the constant map to `⊤` is monotone, but an empty maximizer node is worth
`⊥` before and after the map. -/
example : minimax true ((GameTree.node [] : GameTree (Fin 2)).map (fun _ => (⊤ : Fin 2))) ≠
    (fun _ => (⊤ : Fin 2)) (minimax true (GameTree.node [] : GameTree (Fin 2))) := by
  decide

/-- A max node choosing between a fair chance on `0` and `2`, worth `1`, and a sure `6 / 5`. -/
private noncomputable def expectimaxChoice : ChanceTree :=
  .maxNode [.chanceNode [(1 / 2, .leaf 0), (1 / 2, .leaf 2)], .leaf (6 / 5)]

/-- The same tree with every leaf value squared, a monotone map on nonnegative values. -/
private noncomputable def expectimaxChoiceSq : ChanceTree :=
  .maxNode [.chanceNode [(1 / 2, .leaf 0), (1 / 2, .leaf 4)], .leaf (36 / 25)]

/-- Expectimax does not commute with monotone maps: the original tree prefers the sure leaf,
worth `6 / 5`, while the squared tree prefers the chance node, worth `2`, not `(6 / 5) ^ 2`. -/
example : expectimax expectimaxChoice = 6 / 5 ∧ expectimax expectimaxChoiceSq = 2 ∧
    expectimax expectimaxChoiceSq ≠ expectimax expectimaxChoice ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [expectimaxChoice, expectimaxChoiceSq, expectimax, expectimaxMax, expectimaxChance]

end Cslib.Algorithms.Lean.MonotoneLeafMapTest
