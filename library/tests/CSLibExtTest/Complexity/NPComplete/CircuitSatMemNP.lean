/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircuitSatMemNP

/-!
# CIRCUIT SAT NP membership tests

The tests decide `NOT x₀` (accepted), `x₀ AND NOT x₀` (rejected) and a circuit that reads the
last of `2⁶⁴` variables (accepted: the number of variables is written in binary), and they extract
the verifier that NP membership provides. The circuits `NOT x₀` and `x₀ AND NOT x₀` are copied from
the tests of the CIRCUIT SAT definitions, and the last test follows the NP membership tests of
CONJUNCTIVE BOOLEAN QUERY.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircuitSatMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircuitSat

-- `NOT x₀`: gate `0` reads variable `0`, gate `1` negates input `1`, which is gate `0`.
private def notX : CircuitSatInstance := (1, [(3, 0, 0), (2, 1, 0)])

private theorem notX_accepted : circuitSatDec (bitEncode notX) = true := by
  classical
  simp only [circuitSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed notX; decide, [false], rfl, by decide⟩

-- `x₀ AND NOT x₀`: gate `2` conjoins inputs `1` and `2`, which are gates `0` and `1`.
private def xAndNotX : CircuitSatInstance := (1, [(3, 0, 0), (2, 1, 0), (0, 1, 2)])

private theorem xAndNotX_rejected : circuitSatDec (bitEncode xAndNotX) = false := by
  classical
  simp only [circuitSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, a, ha, h⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ha
  cases b <;> revert h <;> decide

-- The only gate reads the last of `2⁶⁴` variables, so setting it to true satisfies the circuit.
example : circuitSatDec
    (bitEncode ((2 ^ 64, [(3, 2 ^ 64 - 1, 0)]) : CircuitSatInstance)) = true := by
  classical
  simp only [circuitSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, List.replicate (2 ^ 64) true, List.length_replicate, ?_⟩
  · intro p hp
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hp
    subst hp
    simp
  · have h : (List.replicate (2 ^ 64) true).getD (2 ^ 64 - 1) false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by simp)]
      rfl
    simp only [EvalCircuit, List.foldl_cons, List.foldl_nil, List.nil_append, GateValue, h,
      List.getLast?_singleton]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode notX).length ∧ R (bitEncode notX, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode xAndNotX).length →
      R (bitEncode xAndNotX, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := circuitSat_mem_NP
  refine ⟨p, R, hR, (h _).mp notX_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode xAndNotX, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [xAndNotX_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CircuitSatMemNP
