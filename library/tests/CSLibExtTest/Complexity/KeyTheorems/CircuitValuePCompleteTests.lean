/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete

/-!
Tests for `CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete`:
1. `cvCircuitEval_empty_circuit`: evaluating an empty circuit on empty input yields `[]`.
2. `cvpDec_empty_circuit_false`: `cvpDec` rejects an empty circuit on zero inputs.
3. `cvpDec_const_true`: `cvpDec` accepts a single constant-true gate on zero inputs.
4. `cvpDec_const_false`: `cvpDec` rejects a single constant-false gate on zero inputs.
5. `cvpDec_and_not_accept`: `cvpDec` accepts `(x₀ ∧ ¬x₁)` on `[true, false]`.
6. `cvpDec_and_not_reject`: `cvpDec` rejects `(x₀ ∧ ¬x₁)` on `[true, true]`.
7. `cvpDec_length_mismatch_false`: `cvpDec` rejects when `assign.length ≠ n`.
8. `cvpDec_ill_formed_false`: `cvpDec` rejects a circuit with a self-reference.
9. `cvpDec_malformed_bits_false`: `cvpDec` rejects a malformed bitstring `[]`.
10. `cvp_p_complete_type`: type-checks `cvp_p_complete`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePCompleteTests

open MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Classes

private theorem decide_eq_true_explicit {P : Prop} {inst : Decidable P} :
    (@decide P inst = true) ↔ P := decide_eq_true_iff

private theorem decide_eq_false_explicit {P : Prop} {inst : Decidable P} :
    (@decide P inst = false) ↔ ¬ P := decide_eq_false_iff_not

theorem cvCircuitEval_empty_circuit :
    cvCircuitEval (n := 0) [] [] = [] := rfl

theorem cvpDec_empty_circuit_false :
    cvpDec (bitEncode (0, ([] : List CVGate), ([] : List Bool))) = false := by
  unfold cvpDec
  rw [bitDecode_bitEncode]
  exact decide_eq_false_explicit.mpr fun ⟨_, _, h⟩ => by simp [cvCircuitEval, circuitEval] at h

theorem cvpDec_const_true :
    cvpDec (bitEncode (0, ([(1, [1])] : List CVGate), ([] : List Bool))) = true := by
  unfold cvpDec
  rw [bitDecode_bitEncode]
  refine decide_eq_true_explicit.mpr ⟨?_, rfl, rfl⟩
  intro idx hidx
  simp only [List.length_map, List.length_singleton] at hidx
  have : idx = 0 := by omega
  subst this
  simp [acGateOfPair, gateInputs]

theorem cvpDec_const_false :
    cvpDec (bitEncode (0, ([(1, [0])] : List CVGate), ([] : List Bool))) = false := by
  unfold cvpDec
  rw [bitDecode_bitEncode]
  exact decide_eq_false_explicit.mpr fun ⟨_, _, h⟩ => by
    simp [cvCircuitEval, circuitEval, acGateOfPair, gateValue] at h

private def andNotCircuit : List CVGate :=
  [(0, [0]), (0, [1]), (2, [1]), (3, [0, 2])]

private theorem andNotCircuit_wf : CVWellFormed (n := 2) andNotCircuit := by
  intro idx hidx
  simp only [andNotCircuit, List.length_map, List.length_cons, List.length_nil] at hidx
  interval_cases idx <;> simp [andNotCircuit, acGateOfPair, gateInputs]

theorem cvpDec_and_not_accept :
    cvpDec (bitEncode (2, andNotCircuit, [true, false])) = true := by
  unfold cvpDec
  rw [bitDecode_bitEncode]
  exact decide_eq_true_explicit.mpr ⟨andNotCircuit_wf, rfl, by decide⟩

theorem cvpDec_and_not_reject :
    cvpDec (bitEncode (2, andNotCircuit, [true, true])) = false := by
  have heval : (cvCircuitEval (n := 2) andNotCircuit [true, true]).getLast? = some false := by
    decide
  unfold cvpDec
  rw [bitDecode_bitEncode]
  exact decide_eq_false_explicit.mpr fun ⟨_, _, h⟩ => by rw [heval] at h; cases h

theorem cvpDec_length_mismatch_false :
    cvpDec (bitEncode (2, ([(1, [1])] : List CVGate), [true])) = false := by
  unfold cvpDec
  rw [bitDecode_bitEncode]
  exact decide_eq_false_explicit.mpr fun ⟨_, h, _⟩ => by simp at h

theorem cvpDec_ill_formed_false :
    cvpDec (bitEncode (0, ([(2, [0])] : List CVGate), ([] : List Bool))) = false := by
  have hnotwf : ¬ CVWellFormed (n := 0) [(2, [0])] := by
    intro hwf
    have h0 := hwf 0 (by simp)
    simp [acGateOfPair, gateInputs] at h0
  unfold cvpDec
  rw [bitDecode_bitEncode]
  exact decide_eq_false_explicit.mpr fun ⟨h, _, _⟩ => hnotwf h

theorem cvpDec_malformed_bits_false :
    cvpDec [] = false := by
  have hnone : bitDecode (α := ℕ × List CVGate × List Bool) [] = none := rfl
  simp [cvpDec, hnone]

theorem cvp_p_complete_type :
    cvpDec ∈ MetaMathlibExt.ComplexityTheory.P ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.P →
          Cslib.Complexity.Classes.LogSpaceRed L cvpDec :=
  cvp_p_complete

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePCompleteTests
