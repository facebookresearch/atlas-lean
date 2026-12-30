/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs

/-!
# Tests for the HAMILTONIAN CIRCUIT on circle graphs definitions

Crossing and nested chords, a chord model with too few chords, and a malformed chord model.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs

open MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)
open MetaMathlibExt.BitstringEncoding

example : (circleGraph [(0, 2), (1, 3)]).Adj 0 1 :=
  (SimpleGraph.fromRel_adj _ _ _).mpr (by decide)

example : ¬ (circleGraph [(0, 3), (1, 2)]).Adj 0 1 := by
  rw [circleGraph, SimpleGraph.fromRel_adj]
  decide

example : circleGraphHamiltonianCircuitDec
    (bitEncode ([(0, 2), (1, 3)] : CircleGraphHamiltonianCircuitInstance)) = false := by
  simp [circleGraphHamiltonianCircuitDec, CircleGraphHamiltonianCircuitFeasible]

example : circleGraphHamiltonianCircuitDec
    (bitEncode ([(0, 3), (1, 3), (2, 5)] : CircleGraphHamiltonianCircuitInstance)) = false := by
  simp [circleGraphHamiltonianCircuitDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs
