/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.TournamentTriangleReversal

namespace TournamentTriangleReversalTest
open TournamentInterchange MathlibExt.GraphTheory.TournamentScoreSequenceWanted

-- The rim is 0→1→2→3→0. The first chord points from 0 to 2, so the
-- triangle meeting 3 must run first. Reversing that chord reverses the order.
private def square (i j : Fin 4) :=
  decide (if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then j < i else i < j)
private def square' (i j : Fin 4) :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then square j i else square i j
private abbrev fan₁ : List (Fin 4 × Fin 4 × Fin 4) := [(0, 2, 3), (0, 1, 2)]
private abbrev fan₂ : List (Fin 4 × Fin 4 × Fin 4) := [(0, 1, 2), (0, 2, 3)]
example : IsTournament square ∧ IsTournament square' := by unfold IsTournament; decide +kernel
example : triangleFan square 0 1 2 [3] = fan₁ ∧ triangleFan square' 0 1 2 [3] = fan₂ := by
  decide +kernel
example : replay square fan₂ = none ∧ replay square' fan₁ = none := by decide +kernel
private abbrev target := reverseCycle square 0 [1, 2, 3]
example : replay square fan₁ = some target ∧ target 0 2 = square 0 2 ∧ target 1 3 = square 1 3 ∧
    (disagreement square target).card = 4 := by decide +kernel
example : ((solve? square target).map List.length = some 2) ∧
    ((solve? square target).bind (replay square) = some target) := by decide +kernel

-- Two disjoint cyclic triples, all cross games going from the first block
-- to the second. Repair really uses two separate cycles, not a relabeling.
private def blocks (x y : Fin 6) := decide (if x.val / 3 = y.val / 3 then
  (x.val + 1) % 3 = y.val % 3 else x.val / 3 < y.val / 3)
private def blocks' (x y : Fin 6) := if x.val / 3 = y.val / 3 then blocks y x else blocks x y
example : IsTournament blocks ∧ IsTournament blocks' ∧ (disagreement blocks blocks').card = 6 := by
  unfold IsTournament; decide +kernel
example : (solve? blocks blocks').map List.length = some 2 ∧
    (solve? blocks blocks').bind (replay blocks) = some blocks' := by decide +kernel
private def opposites (i j : Fin 2) := decide (i < j)
private def opposites' (i j : Fin 2) := decide (j < i)
example : score opposites 0 = score opposites' 1 ∧ score opposites 1 = score opposites' 0 ∧
    solve? opposites opposites' = none := by decide +kernel
example : ¬ ∃ p, replay opposites p = some opposites' := by
  rw [← score_iff_script (by unfold IsTournament; decide) (by unfold IsTournament; decide)]
  decide +kernel

-- A five-player regular tournament has five distinct moves, although every
-- oriented triple representing one move admits three cyclic listings.
private def ring (i j : Fin 5) := decide (j = i + 1 ∨ j = i + 2)
private def vertex : Fiber (n := 5) (fun _ => 2) :=
  ⟨ring, by unfold IsTournament; decide +kernel, by decide +kernel⟩
example : ((graph (fun _ : Fin 5 => 2)).neighborSet vertex).ncard = 5 := by
  rw [fiber_degree]; decide +kernel

-- Empty and identical realizations are connected by the empty script.
example : solve? (fun _ _ : Fin 0 => false) (fun _ _ => false) = some [] := by decide +kernel
example : solve? square square = some [] := by decide +kernel

-- Equal row sums need not give a script on ordinary matrices that are not tournaments.
-- Each has just one arc from 0, but to a different opponent; there is no cycle to repair.
private abbrev lone (v : Fin 3) := fun x y : Fin 3 => decide (x = 0 ∧ y = v)

example : (∀ i, score (lone 1) i = score (lone 2) i) ∧
    solve? (lone 1) (lone 2) = none := by decide +kernel

end TournamentTriangleReversalTest
