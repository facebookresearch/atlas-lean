/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DominationEdgeStability
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-! # Legal moves, starter dependence, and sharp edge stability -/

open MathlibExt.GameTheory.DominationEdgeStability SimpleGraph Finset
open scoped Sym2

-- On a three-vertex path with the center already dominated, selecting the center is still
-- legal and ends the game in one turn. Staller can instead arrange two turns.
example :
    let U : Finset (Fin 3) := {0, 2}
    1 ∉ U ∧ 1 ∈ legal (pathGraph 3) U ∧ remaining (pathGraph 3) U 1 = ∅ ∧
      length (pathGraph 3) false U = 1 ∧ length (pathGraph 3) true U = 2 := by decide

-- Predominating the middle of a three-vertex path does not forbid playing there; covering
-- an endpoint as well collapses both starter lengths to one.
example (t : Bool) : length (pathGraph 3) t ({0,1} : Finset (Fin 3))ᶜ = 1 ∧
    length (pathGraph 3) t ({0,1} : Finset (Fin 3))ᶜ ≤ length (pathGraph 3) t ({1} : Finset _)ᶜ := by
  refine ⟨?_, continuation _ _ _ (by decide) t⟩
  cases t <;> decide

-- Two components: a pentagon and a separate edge. With Dominator starting, erasing the
-- separate edge increases the optimal length by the full two turns.
private def edges : Finset (Sym2 (Fin 7)) :=
  {s(0,1), s(1,2), s(2,3), s(3,4), s(4,0), s(5,6)}
private def board := fromEdgeSet (↑edges : Set (Sym2 (Fin 7)))
private instance : DecidableRel board.Adj := fun _ _ =>
  inferInstanceAs (Decidable ((fromEdgeSet (↑edges : Set (Sym2 (Fin 7)))).Adj _ _))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
example : length board false univ = 3 ∧ length (board.deleteEdges {s(5,6)}) false univ = 5 := by
  decide

-- Edge removal is not monotone in the other direction either: splitting this path into
-- a two-vertex path and a three-vertex path shortens optimal play for Dominator.
example : length (pathGraph 5) false univ = 3 ∧
    length ((pathGraph 5).deleteEdges {s(1, 2)}) false univ = 2 := by decide

-- If both endpoints are covered initially, removing their edge cannot change either length.
example (t : Bool) :
    let G := pathGraph 4
    let U : Finset (Fin 4) := {0,3}
    length G t U = length (G.deleteEdges {s(1,2)}) t U := by cases t <;> decide
