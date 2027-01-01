/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MonotoneCircuitValue

/-!
# Tests for the monotone circuit value problem

The Circuit Value Problem is P-complete in the sense defined here, by the known theorem. The circuit
with one input of value true and an OR of that input with itself has allowed records and is
accepted. The circuit with one input of value false and its negation is rejected. No example assumes
a hypothesis.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision.CircuitValue MetaMathlibExt.BitstringEncoding

namespace CSLibExtTest.Algorithms.Lean.MDP.MonotoneCircuitValue

/-- The Circuit Value Problem is P-complete: this is the P-completeness theorem of that problem. -/
example : Cslib.Complexity.Classes.PComplete
    MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.cvpDec :=
  MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.cvp_p_complete

/-- One input and an OR of it with itself. -/
def orCircuit : List (ℕ × List ℕ) := [(0, [0]), (4, [0, 0])]

/-- The records are allowed. -/
example : IsMonotoneGateList 1 orCircuit := by decide

/-- The circuit is accepted when its input bit is true. -/
example : mcvpDec (bitEncode ((1, orCircuit, [true]) : ℕ × List (ℕ × List ℕ) × List Bool)) =
    true := by
  simp only [mcvpDec, bitDecode_bitEncode]
  decide

/-- The circuit with a negation of a false input is rejected, although its last gate is true. -/
example : mcvpDec (bitEncode ((1, [(0, [0]), (2, [0])], [false]) :
    ℕ × List (ℕ × List ℕ) × List Bool)) = false := by
  simp only [mcvpDec, bitDecode_bitEncode]
  decide

end CSLibExtTest.Algorithms.Lean.MDP.MonotoneCircuitValue
