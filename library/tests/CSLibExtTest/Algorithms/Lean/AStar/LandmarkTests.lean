/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.AStar.Landmark

/-!
# Tests for landmark heuristics

* With no landmarks the heuristic is `0`.
* A landmark heuristic is admissible for its goal (`admissible_of_consistent`).
* A* with a landmark heuristic is optimal: its finite path weights are realized by paths and no
  path is lighter (`aStar_distance_realized`, `aStar_distance_minimal`).
-/

namespace CSLibExtTest.Algorithms.Lean.AStar.Landmark

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.AStar Cslib.Algorithms.Lean.DirectedAdjacency

variable {n : ℕ}

example (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ) (goal v : Fin n) :
    landmarkHeuristic graph weight ∅ goal v = 0 := by
  simp [landmarkHeuristic]

example (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ)
    (landmarks : Finset (Fin n)) (goal : Fin n) :
    Admissible graph weight (landmarkHeuristic graph weight landmarks goal) goal :=
  admissible_of_consistent (landmarkHeuristic_consistent graph weight landmarks goal).1
    (landmarkHeuristic_consistent graph weight landmarks goal).2

example (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ)
    (landmarks : Finset (Fin n)) (source goal : Fin n) {g d : ℕ}
    (hg : (aStar graph weight (landmarkHeuristic graph weight landmarks goal) source).ret.g.get
      goal = some g)
    (hd : HasPathWeight graph weight source goal d) :
    HasPathWeight graph weight source goal g ∧ g ≤ d := by
  have hc := (landmarkHeuristic_consistent graph weight landmarks goal).1
  exact ⟨aStar_distance_realized source hc hg, aStar_distance_minimal source hc hg hd⟩

end CSLibExtTest.Algorithms.Lean.AStar.Landmark
