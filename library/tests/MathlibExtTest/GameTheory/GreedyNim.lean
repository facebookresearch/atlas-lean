/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GreedyNim
import Mathlib.Tactic

/-!
**Greedy and unrestricted moves give different winners.**
Test the misère position $(2,2,1)$, terminal heaps, tied units and a unique large heap.
In unrestricted Nim the unit can be deleted immediately; with the greedy rule this move is
forbidden. A separate finite game-tree check uses no xor or maximum-parity formula.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §§1 and 4, for the rules and Theorems 4–5; the comparison
positions and the unrestricted tree check are supplied here.
-/

namespace MathlibExtTest.GameTheory.GreedyNim

open MathlibExt.GameTheory.GreedyNim Multiset

private def freeOptions (s : List ℕ) : List (List ℕ) :=
  (List.finRange s.length).flatMap fun i => (List.range (s.get i)).map (s.set i.val)

-- `none` means the depth did not suffice: it is not counted as a win or a loss. Terminal
-- positions return `some false` because the player with no move wins under misère rules.
private def freeMisereLoss : ℕ → List ℕ → Option Bool
  | 0, s => if (freeOptions s).isEmpty then some false else none
  | fuel + 1, s => do
    let moves := freeOptions s
    if moves.isEmpty then return false
    return (← moves.mapM (freeMisereLoss fuel)).all (!·)

example : Losing true ({2, 2, 1} : Multiset ℕ) ∧ freeMisereLoss 5 [2, 2, 1] = some false :=
  ⟨(misere_losing_iff _).mpr (by decide), by decide⟩

example : [2, 2, 0] ∈ freeOptions [2, 2, 1] ∧ freeMisereLoss 4 [2, 2, 0] = some true ∧
    ¬ Move ({2, 2, 1} : Multiset ℕ) {2, 2, 0} := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have a : Losing true ({2, 2, 1} : Multiset ℕ) := (misere_losing_iff _).mpr (by decide)
  have b : Losing true ({2, 2, 0} : Multiset ℕ) := (misere_losing_iff _).mpr (by decide)
  exact ((Losing.eq_1 ..).mp a).2 _ h b

example : Losing false ({0, 0} : Multiset ℕ) ∧ ¬ Losing true ({0, 0} : Multiset ℕ) := by
  rw [normal_losing_iff, misere_losing_iff]; decide

example : ¬ Losing false ({1, 1, 1} : Multiset ℕ) ∧ Losing true ({1, 1, 1} : Multiset ℕ) := by
  rw [normal_losing_iff, misere_losing_iff]; decide

-- Removing three stones on a single turn is legal; among the two unit-endgame targets,
-- leaving three units rather than two wins under the misère convention.
example : Move (4 ::ₘ {1, 1}) (1 ::ₘ {1, 1}) ∧ Losing true (1 ::ₘ {1, 1}) ∧
    ¬ Losing true (0 ::ₘ {1, 1}) := by
  refine ⟨.reduce _ (by decide) (by decide), ?_⟩
  rw [misere_losing_iff, misere_losing_iff]; decide

end MathlibExtTest.GameTheory.GreedyNim
