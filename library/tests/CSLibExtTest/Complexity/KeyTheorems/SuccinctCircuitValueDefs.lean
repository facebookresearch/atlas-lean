/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete

open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding

/-- Bits are listed least significant first. -/
example : scvBitsOf 6 4 = [false, true, true, false] := by decide

example : scvBitsToNum [false, true, true, false] = 6 := rfl

private theorem dec_eq_true_iff (n : ℕ) (C : List SCVGate) (x : List Bool) :
    succinctCircuitValueDec (bitEncode ((n, C, x) : ℕ × List SCVGate × List Bool)) = true ↔
      x.length = n ∧ succDescWellFormed C n ∧ succWellFormed C n ∧
        (succEval C n x).getLast? = some true := by
  simp only [succinctCircuitValueDec, bitDecode_bitEncode, decide_eq_true_eq]

/-- The empty list of gates describes no circuit. -/
example (n : ℕ) (x : List Bool) :
    succinctCircuitValueDec (bitEncode ((n, [], x) : ℕ × List SCVGate × List Bool)) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  exact fun h => absurd h.2.1.1 (by simp)

/-- A description of the circuit without inputs whose only gate is the constant `b`. -/
private def constant (b : Bool) : List SCVGate := [(1, [if b then 0 else 1]), (1, [0]), (1, [1])]

example : succinctCircuitValueDec
    (bitEncode ((0, constant true, []) : ℕ × List SCVGate × List Bool)) = true := by
  refine (dec_eq_true_iff ..).mpr ⟨rfl, ?_, fun i hi => ?_, by decide⟩
  · unfold succDescWellFormed WellFormedCircuit
    decide
  · obtain rfl : i = 0 := by simpa using hi
    simp [show succGateInfo (constant true) 0 0 = (4, 0, 0) by decide]

example : succinctCircuitValueDec
    (bitEncode ((0, constant false, []) : ℕ × List SCVGate × List Bool)) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  exact fun h => absurd h.2.2.2 (by decide)

/-- A description of the circuit with one input whose second gate is the negation of the input. -/
private def negation : List SCVGate := [(0, [0]), (0, [0]), (1, [0]), (1, [0]), (1, [0])]

private theorem info_negation : succGateInfo negation 1 0 = (0, 0, 0) ∧
    succGateInfo negation 1 1 = (3, 0, 0) := by decide

example : succinctCircuitValueDec
    (bitEncode ((1, negation, [false]) : ℕ × List SCVGate × List Bool)) = true := by
  refine (dec_eq_true_iff ..).mpr ⟨rfl, ?_, fun i hi => ?_, by decide⟩
  · unfold succDescWellFormed WellFormedCircuit
    decide
  · interval_cases i <;> simp [info_negation]

example : succinctCircuitValueDec
    (bitEncode ((1, negation, [true]) : ℕ × List SCVGate × List Bool)) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  exact fun h => absurd h.2.2.2 (by decide)

/-- The input must have as many bits as the circuit has inputs. -/
example : succinctCircuitValueDec
    (bitEncode ((1, negation, []) : ℕ × List SCVGate × List Bool)) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  exact fun h => absurd h.1 (by decide)

/-- A description in which the second gate is its own negation. -/
private def loop : List SCVGate := [(0, [0]), (0, [0]), (1, [0]), (0, [0]), (1, [0])]

example (x : List Bool) : succinctCircuitValueDec
    (bitEncode ((1, loop, x) : ℕ × List SCVGate × List Bool)) = false := by
  rw [← Bool.not_eq_true, dec_eq_true_iff]
  intro h
  have := h.2.2.1 1 (by norm_num)
  simp [show succGateInfo loop 1 1 = (3, 1, 0) by decide] at this

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete
