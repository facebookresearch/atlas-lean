/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteMemNP

/-! # Checks for the numbered tour and the two-vertex deletion test -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

example : hamiltonianCircuitThreeConnectedCubicBipartiteDec ∈ Cslib.Complexity.NP :=
  hamiltonianCircuitThreeConnectedCubicBipartite_mem_NP

private def square : Rows := [(0, 1), (1, 2), (2, 3), (3, 0)]
private def around : Rows := [(0, 0), (1, 1), (2, 2), (3, 3)]

-- The cycle alone has a tour but deleting opposite vertices separates the other two.
example : Circuit square around ∧ ¬ Chords square around := by
  unfold Circuit Chords Edge square around
  decide

-- Both diagonals are needed, and their orientation is irrelevant.
example : Chords ((2, 0) :: (1, 3) :: square) around ∧ ¬ Chords ((2, 0) :: square) around := by
  unfold Chords Edge square around
  constructor <;> decide

example : Cubic ((2, 0) :: (1, 3) :: square) around ∧ ¬ Cubic square around := by
  unfold Cubic Edge square around
  decide

-- A repeated key or a repeated vertex invalidates the numbering.
example : Permutation 4 around ∧ ¬ Permutation 4 [(0, 0), (1, 1), (1, 2), (3, 3)] ∧
    ¬ Permutation 4 [(0, 0), (1, 1), (2, 2), (3, 2)] := by
  simp [Permutation, Ordered, around]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
