/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.TwoBreakScenarios
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for 2-break scenarios
-/

namespace DomainsTest.Biology.ComputationalBiology.TwoBreakScenarios

open Domains.Biology.ComputationalBiology.TwoBreakScenarios
open Domains.Biology.ComputationalBiology.TwoBreakScenarios.TwoColouredGraph

/-! A square: the black edges `{0, 1}`, `{2, 3}` and the gray edges `{1, 2}`, `{3, 0}` form one
alternating cycle through the four vertices, a circle. The 2-break that replaces `{1, 0}` and
`{2, 3}` by `{1, 2}` and `{0, 3}` makes the black edges equal to the gray ones. -/

private def square : TwoColouredGraph (Fin 4) := ⟨{s(0, 1), s(2, 3)}, {s(1, 2), s(3, 0)}⟩

example : square.IsEulerian := by unfold IsEulerian; decide

example : square.IsCircle := by unfold IsCircle; decide

example : square.numEdges = 2 := rfl

example : IsScenario square [twoBreak 1 0 2 3] :=
  ⟨⟨1, 0, 2, 3, rfl⟩, by decide,
    (by decide : square.black - (twoBreak 1 0 2 3).1 + (twoBreak 1 0 2 3).2 = square.gray)⟩

-- The empty list is no scenario: the black edges differ from the gray ones.
example : ¬ IsScenario square [] := by
  change ¬ square.black = square.gray
  decide

-- The other way of rejoining `{0, 1}` and `{2, 3}` leaves black edges that are no gray edges.
example : ¬ IsScenario square [twoBreak 0 1 2 3] := by
  rintro ⟨-, -, h⟩
  change square.black - (twoBreak 0 1 2 3).1 + (twoBreak 0 1 2 3).2 = square.gray at h
  revert h
  decide

-- A 2-break must remove two black edges that are there.
example : ¬ IsScenario square [twoBreak 1 2 3 0] := by
  rintro ⟨-, h, -⟩
  revert h
  decide

-- The walk `0 1 2 3` is an alternating Eulerian circuit of the square.
example : IsAlternatingEulerCircuit square
    (fun i => ![0, 1, 2, 3] (Fin.cast (by decide : 2 * square.numEdges = 4) i)) := by
  unfold IsAlternatingEulerCircuit
  decide

-- So is the walk `1 0 3 2` in the other direction.
example : IsAlternatingEulerCircuit square
    (fun i => ![1, 0, 3, 2] (Fin.cast (by decide : 2 * square.numEdges = 4) i)) := by
  unfold IsAlternatingEulerCircuit
  decide

-- The walk `0 1 3 2` takes `{1, 3}` as a gray step, which is no gray edge.
example : ¬ IsAlternatingEulerCircuit square
    (fun i => ![0, 1, 3, 2] (Fin.cast (by decide : 2 * square.numEdges = 4) i)) := by
  unfold IsAlternatingEulerCircuit
  decide

/-! A black loop counts twice at its vertex: the graph with the black edges `{0, 0}`, `{1, 2}` and
the gray edges `{0, 1}`, `{0, 2}` is Eulerian, and not a circle. -/

private def loopy : TwoColouredGraph (Fin 3) := ⟨{s(0, 0), s(1, 2)}, {s(0, 1), s(0, 2)}⟩

example : loopy.blackDegree 0 = 2 ∧ loopy.grayDegree 0 = 2 := by decide

example : loopy.IsEulerian := by unfold IsEulerian; decide

example : ¬ loopy.IsCircle := by unfold IsCircle; decide

-- One black edge `{0, 1}` and one gray edge `{1, 2}` do not make an Eulerian graph.
example : ¬ (⟨{s(0, 1)}, {s(1, 2)}⟩ : TwoColouredGraph (Fin 3)).IsEulerian := by
  unfold IsEulerian
  decide

/-! Two squares side by side, on the vertices `0, 1, 2, 3` and `4, 5, 6, 7`. Splitting the edges
by square is a decomposition into two Eulerian parts; putting all edges in one part is another;
an empty part is not allowed. -/

private def left : TwoColouredGraph (Fin 8) := ⟨{s(0, 1), s(2, 3)}, {s(1, 2), s(3, 0)}⟩
private def right : TwoColouredGraph (Fin 8) := ⟨{s(4, 5), s(6, 7)}, {s(5, 6), s(7, 4)}⟩
private def twoSquares : TwoColouredGraph (Fin 8) :=
  ⟨left.black + right.black, left.gray + right.gray⟩

example : IsCycleDecomposition twoSquares [left, right] := by
  unfold IsCycleDecomposition IsEulerian
  decide

example : IsCycleDecomposition twoSquares [twoSquares] := by
  unfold IsCycleDecomposition IsEulerian
  decide

example : ¬ IsCycleDecomposition twoSquares [left, right, ⟨0, 0⟩] := by
  unfold IsCycleDecomposition IsEulerian
  decide

-- A part that is not Eulerian is not allowed.
example : ¬ IsCycleDecomposition twoSquares
    [⟨{s(0, 1), s(2, 3)}, {s(1, 2), s(7, 4)}⟩, ⟨{s(4, 5), s(6, 7)}, {s(5, 6), s(3, 0)}⟩] := by
  unfold IsCycleDecomposition IsEulerian
  decide

-- One 2-break on each square sorts the graph, and the two 2-breaks split along the squares.
private theorem left_sorted : IsScenario left [twoBreak 1 0 2 3] :=
  ⟨⟨1, 0, 2, 3, rfl⟩, by decide,
    (by decide : left.black - (twoBreak 1 0 2 3).1 + (twoBreak 1 0 2 3).2 = left.gray)⟩

private theorem right_sorted : IsScenario right [twoBreak 5 4 6 7] :=
  ⟨⟨5, 4, 6, 7, rfl⟩, by decide,
    (by decide : right.black - (twoBreak 5 4 6 7).1 + (twoBreak 5 4 6 7).2 = right.gray)⟩

example : IsScenario twoSquares [twoBreak 1 0 2 3, twoBreak 5 4 6 7] :=
  ⟨⟨1, 0, 2, 3, rfl⟩, by decide, ⟨5, 4, 6, 7, rfl⟩, by decide,
    (by decide : twoSquares.black - (twoBreak 1 0 2 3).1 + (twoBreak 1 0 2 3).2 -
      (twoBreak 5 4 6 7).1 + (twoBreak 5 4 6 7).2 = twoSquares.gray)⟩

example : SplitsAlong [twoBreak 1 0 2 3, twoBreak (5 : Fin 8) 4 6 7] [left, right] := by
  refine ⟨[0, 1], rfl, by decide, fun p hp => ?_⟩
  have hp' : p = 0 ∨ p = 1 := by simp at hp; omega
  rcases hp' with rfl | rfl
  · exact left_sorted
  · exact right_sorted

-- Assigning both 2-breaks to the left square leaves the right square without 2-breaks, so it
-- stays unsorted.
example : ¬ IsScenario right
    ((([twoBreak 1 0 2 3, twoBreak (5 : Fin 8) 4 6 7].zip [0, 0]).filter
      fun x => x.2 == 1).map Prod.fst) := by
  change ¬ right.black = right.gray
  decide

/-! The circles on the positions of closed alternating walks. -/

example : (circle 1).IsCircle := by unfold IsCircle; decide

example : (circle 2).IsCircle := by unfold IsCircle; decide

example : (circle 3).IsCircle := by unfold IsCircle; decide

example : (circle 5).IsCircle := isCircle_circle 5

-- The circle on no positions has no edges.
example : (circle 0).black = 0 ∧ (circle 0).gray = 0 := by decide

example : (circle 2).black = {s(0, 1), s(2, 3)} ∧ (circle 2).gray = {s(1, 2), s(3, 0)} := by
  decide

/-! Images and costs of exchanges. -/

example : mapExchange (fun i : Fin 4 => (i : ℕ)) (twoBreak 1 0 2 3) = twoBreak 1 0 2 3 := by
  decide

example (φ : Exchange (Fin 4) → ℝ) :
    cost φ [twoBreak 1 0 2 3, twoBreak 0 1 2 3] = φ (twoBreak 1 0 2 3) + φ (twoBreak 0 1 2 3) := by
  simp [cost]

end DomainsTest.Biology.ComputationalBiology.TwoBreakScenarios
