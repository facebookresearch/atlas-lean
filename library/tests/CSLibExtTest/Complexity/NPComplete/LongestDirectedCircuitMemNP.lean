/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestDirectedCircuitMemNP

/-!
# Tests for LONGEST DIRECTED CIRCUIT membership
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestDirectedCircuitMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit
open Cslib.Algorithms.Lean

-- Oppositely oriented arcs are allowed. Both are needed to reach the bound, and the two
-- unused vertices need not be part of the circuit.
private abbrev twoCycle : LongestDirectedCircuitInstance := (4, [(0, 2, 3), (2, 0, 5)], 8)

-- `[false]` and `[false, true]` both decode to 2. A second arc with the same endpoints
-- is disallowed even if the encodings and weights differ.
private def repeated : List Bool :=
  delimit (bitEncode (4 : ℕ)) ++ delimit
    (delimit (delimit [false] ++ delimit [] ++ [true]) ++
      delimit (delimit [false, true] ++ delimit [] ++ [true, true]) ++
      delimit (bitEncode ((0, 2, 3) : ℕ × ℕ × ℕ))) ++ bitEncode (1 : ℕ)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoCycle).length ∧
      R (bitEncode twoCycle, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval repeated.length → R (repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := longestDirectedCircuit_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_⟩
  · simp only [longestDirectedCircuitDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, [0, 2], ?_, by decide⟩
    unfold TopologicalSort.DirectedCycleIn DirectedAdjacency.Edge
    decide
  · have hd : bitDecode (α := LongestDirectedCircuitInstance) repeated =
        some (4, [(2, 0, 1), (2, 0, 3), (0, 2, 3)], 1) := by decide
    intro w hw
    apply Bool.eq_false_iff.mpr
    intro hr
    have ha := (h repeated).mpr ⟨w, hw, hr⟩
    simp [longestDirectedCircuitDec, hd, WellFormed] at ha

end CSLibExtTest.Complexity.NPComplete.LongestDirectedCircuitMemNP
