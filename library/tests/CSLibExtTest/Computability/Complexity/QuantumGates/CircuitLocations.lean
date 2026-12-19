/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QuantumGates.CircuitLocations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# Examples of wire lifetimes and consecutive locations

The two gates below share just the middle wire, as in the parenthetical example in Gottesman's
Definition 6. Some preparations and measurements occur while other wires are active.
-/

namespace Cslib.Quantum.CircuitLocationsTest

private def ops : Fin 9 → LocationOp (Fin 3) Unit :=
  ![.prepare 0, .prepare 1, .gate () {0, 1} (by decide), .prepare 2,
    .measure 0, .gate () {1, 2} (by decide), .wait 1, .measure 2, .measure 1]

private def times : Fin 9 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 3, 4]

private abbrev sample : CircuitLocations (Fin 3) Unit where
  steps := 5
  size := 9
  time := times
  op := ops
  first := ![0, 1, 3]
  last := ![4, 8, 7]
  prepare_iff := by decide
  measure_iff := by decide
  within_lifetime := by decide
  covers_once := by unfold ExistsUnique; decide

-- Wire 2 starts late; wire 0 disappears while the other two participate in a gate.
example : ¬ sample.Live 2 0 ∧ sample.Live 2 1 ∧ sample.Live 0 2 ∧ ¬ sample.Live 0 3 := by
  unfold CircuitLocations.Live
  decide

-- The only occurrence on wire 1 at step 3 is an explicit wait. Discarding waits loses coverage.
example : sample.op 6 = .wait 1 ∧
    ¬ ∃ i, sample.time i = 3 ∧ 1 ∈ (sample.op i).support ∧ sample.op i ≠ .wait 1 := by
  decide

-- Two adjacent, two-wire gates share exactly one wire, so either ordering is consecutive.
example : (sample.op 2).support ∩ (sample.op 5).support = {1} ∧
    sample.Consecutive 2 5 ∧ sample.Consecutive 5 2 := by
  unfold CircuitLocations.Consecutive
  decide

-- At adjacent times but disjoint (preparation of 2, measurement of 0); on a common wire but two
-- steps apart (gate at 2, wait at 6); and simultaneous (gate at 2, preparation at 3).
example : ¬ sample.Consecutive 3 4 ∧ ¬ sample.Consecutive 2 6 ∧ ¬ sample.Consecutive 2 3 := by
  unfold CircuitLocations.Consecutive
  decide

-- Each of the two multiwire gates contributes just one occurrence to the size.
example : sample.size = 9 ∧ sample.steps = 5 := by decide

-- Deliberately move the wait to an already occupied step. The gap and collision both fall
-- strictly inside wire 1's lifetime: looking only at its endpoints would miss both defects.
private def movedWait (i : Fin 9) : Fin 5 := if i = 6 then 1 else times i

example : (¬ ∃ i, movedWait i = 3 ∧ 1 ∈ (ops i).support) ∧
    (¬ ∃! i, movedWait i = 1 ∧ 1 ∈ (ops i).support) ∧
    movedWait 2 = movedWait 6 ∧ 1 ∈ (ops 2).support ∧ 1 ∈ (ops 6).support := by
  unfold ExistsUnique
  decide

-- The first gate branches: wire 0 reaches its measurement and wire 1 reaches the other gate.
example : sample.Consecutive 2 4 ∧ sample.Consecutive 2 5 ∧
    sample.op 4 = .measure 0 ∧ sample.op 5 ≠ .measure 0 := by
  unfold CircuitLocations.Consecutive
  decide

#print axioms LocationOp.support
#print axioms CircuitLocations
#print axioms CircuitLocations.Live
#print axioms CircuitLocations.occurs_iff_live
#print axioms CircuitLocations.eq_of_shared_wire_of_time_eq
#print axioms CircuitLocations.first_lt_last
#print axioms CircuitLocations.existsUnique_next_on_wire
#print axioms CircuitLocations.Consecutive
#print axioms CircuitLocations.Consecutive.symm
#print axioms sample

end Cslib.Quantum.CircuitLocationsTest
