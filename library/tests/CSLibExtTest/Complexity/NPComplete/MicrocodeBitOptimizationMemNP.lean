/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MicrocodeBitOptimizationMemNP

/-!
# MICROCODE BIT OPTIMIZATION: NP membership tests

Tests exercise `check`, the raw verifier `checkRaw`, and the existential verifier from
`microcodeBitOptimization_mem_NP` on:
* concrete sparse certificates for `packedInstance = (10, [[0, 1]], 5)`: `[([0], 2, 3), ([1], 6, 7)]`
  passes on both the canonical encoding and a noncanonical encoding, while `[([0, 1], 8, 10)]`
  fails for violating the micro-instruction conflict constraint;
* the degenerate empty-command instance `(0, [], 1)` and empty-instruction instance `(0, [[]], 1)`;
* a well-formed infeasible instance `(2, [[0, 1]], 1)`;
* malformed instances with a duplicate command encoded via two distinct bit payloads, with budget
  `K = 0`, and a truncated bitstring.
-/

namespace CSLibExtTest.Complexity.NPComplete.MicrocodeBitOptimizationMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization

example : microcodeBitOptimizationDec ∈ Cslib.Complexity.NP :=
  microcodeBitOptimization_mem_NP

-- 10 micro-commands, one conflict `{0, 1}`, budget 5:
-- Block 0 = `{0, 2, 3}` (size 3, width 2) and Block 1 = `{1, 4, 5, 6, 7, 8, 9}` (size 7, width 3).
private def packedInstance : MicrocodeBitOptimizationInstance := (10, [[0, 1]], 5)

private def goodCert : List Block := [([0], 2, 3), ([1], 6, 7)]
private def conflictCert : List Block := [([0, 1], 8, 10)]

-- Direct guards on `check` and `checkRaw` for `packedInstance`.
example : check packedInstance goodCert = true := by
  unfold check packedInstance goodCert
  decide

example : checkRaw (bitEncode packedInstance) (bitEncode goodCert) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check packedInstance goodCert
  decide

example : check packedInstance conflictCert = false := by
  unfold check packedInstance conflictCert
  decide

example : checkRaw (bitEncode packedInstance) (bitEncode conflictCert) = false := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check packedInstance conflictCert
  decide

private theorem packedInstance_feasible : MicrocodeBitOptimizationFeasible packedInstance := by
  unfold MicrocodeBitOptimizationFeasible packedInstance
  exact ⟨fun x : Fin 10 => if x.val = 0 ∨ x.val = 2 ∨ x.val = 3 then 0 else 1, by decide⟩

private theorem packedInstance_accepted :
    microcodeBitOptimizationDec (bitEncode packedInstance) = true := by
  have hw : WellFormed packedInstance := by unfold WellFormed packedInstance; decide
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode, hw, packedInstance_feasible]

-- Same instance `(10, [[0, 1]], 5)` with noncanonical payloads:
-- `[false, true, false]` decodes to `10`, `[true]` to `1`, `[true, false]` to `5`.
private def packedRaw : List Bool :=
  delimit [false, true, false] ++
    delimit (delimit (delimit [] ++ delimit [true])) ++ [true, false]

example : packedRaw ≠ bitEncode packedInstance := by decide

private theorem decode_packedRaw :
    bitDecode (α := MicrocodeBitOptimizationInstance) packedRaw = some packedInstance := by
  decide +kernel

example : checkRaw packedRaw (bitEncode goodCert) = true := by
  rw [checkRaw_eq decode_packedRaw (bitDecode_bitEncode _)]
  unfold check packedInstance goodCert
  decide

example : checkRaw packedRaw (bitEncode conflictCert) = false := by
  rw [checkRaw_eq decode_packedRaw (bitDecode_bitEncode _)]
  unfold check packedInstance conflictCert
  decide

private theorem packedRaw_accepted : microcodeBitOptimizationDec packedRaw = true := by
  rw [← packedInstance_accepted]
  simp [microcodeBitOptimizationDec, decode_packedRaw, bitDecode_bitEncode]

-- Degenerate empty-command instances `(0, [], 1)` and `(0, [[]], 1)` are feasible with `[]`.
private def emptyInstance : MicrocodeBitOptimizationInstance := (0, [], 1)
private def emptyInstrInstance : MicrocodeBitOptimizationInstance := (0, [[]], 1)

example : checkRaw (bitEncode emptyInstance) (bitEncode ([] : List Block)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check emptyInstance
  decide

example : checkRaw (bitEncode emptyInstrInstance) (bitEncode ([] : List Block)) = true := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check emptyInstrInstance
  decide

private theorem emptyInstance_accepted :
    microcodeBitOptimizationDec (bitEncode emptyInstance) = true := by
  have hw : WellFormed emptyInstance := by unfold WellFormed emptyInstance; decide
  have hf : MicrocodeBitOptimizationFeasible emptyInstance := ⟨Fin.elim0, by decide⟩
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode, hw, hf]

private theorem emptyInstrInstance_accepted :
    microcodeBitOptimizationDec (bitEncode emptyInstrInstance) = true := by
  have hw : WellFormed emptyInstrInstance := by unfold WellFormed emptyInstrInstance; decide
  have hf : MicrocodeBitOptimizationFeasible emptyInstrInstance := ⟨Fin.elim0, by decide⟩
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode, hw, hf]

-- Infeasible well-formed instance `(2, [[0, 1]], 1)`.
private def tightInstance : MicrocodeBitOptimizationInstance := (2, [[0, 1]], 1)

example : checkRaw (bitEncode tightInstance)
    (bitEncode ([([0], 0, 1), ([1], 0, 1)] : List Block)) = false := by
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check tightInstance
  decide

private theorem tightInstance_rejected :
    microcodeBitOptimizationDec (bitEncode tightInstance) = false := by
  have hf : ¬ MicrocodeBitOptimizationFeasible tightInstance := by
    unfold MicrocodeBitOptimizationFeasible tightInstance; decide
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode, hf]

-- Malformed: command `2` repeated in one micro-instruction using `[false]` and `[false, true]`.
private def noncanonDupRaw : List Bool :=
  delimit (encodeNat 3) ++
    delimit (delimit (delimit [false] ++ delimit [false, true])) ++ encodeNat 2

private theorem decode_noncanonDupRaw :
    bitDecode (α := MicrocodeBitOptimizationInstance) noncanonDupRaw = some (3, [[2, 2]], 2) := by
  decide +kernel

example : checkRaw noncanonDupRaw (bitEncode ([([2], 2, 3)] : List Block)) = false := by
  rw [checkRaw_eq decode_noncanonDupRaw (bitDecode_bitEncode _)]
  unfold check
  decide

-- Malformed: budget `K = 0`.
private def zeroBudgetRaw : List Bool := bitEncode ((0, [], 0) : MicrocodeBitOptimizationInstance)

example : checkRaw zeroBudgetRaw (bitEncode ([] : List Block)) = false := by
  unfold zeroBudgetRaw
  rw [checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check
  decide

-- Truncated bitstring: undecodable.
private def truncatedRaw : List Bool := [true]

example : checkRaw truncatedRaw (bitEncode ([] : List Block)) = false := by
  have dec : bitDecode (α := MicrocodeBitOptimizationInstance) truncatedRaw = none := rfl
  simp [checkRaw, dec]

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode packedInstance).length ∧
      v (bitEncode packedInstance, w) = true) ∧
    (∃ w, w.length ≤ p.eval packedRaw.length ∧ v (packedRaw, w) = true) ∧
    (∃ w, w.length ≤ p.eval (bitEncode emptyInstance).length ∧
      v (bitEncode emptyInstance, w) = true) ∧
    (∃ w, w.length ≤ p.eval (bitEncode emptyInstrInstance).length ∧
      v (bitEncode emptyInstrInstance, w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode tightInstance).length →
      v (bitEncode tightInstance, w) ≠ true) ∧
    (∀ w, w.length ≤ p.eval noncanonDupRaw.length → v (noncanonDupRaw, w) ≠ true) ∧
    (∀ w, w.length ≤ p.eval zeroBudgetRaw.length → v (zeroBudgetRaw, w) ≠ true) ∧
    (∀ w, w.length ≤ p.eval truncatedRaw.length → v (truncatedRaw, w) ≠ true) := by
  obtain ⟨p, v, hv, spec⟩ := microcodeBitOptimization_mem_NP
  refine ⟨p, v, hv, (spec _).mp packedInstance_accepted, (spec _).mp packedRaw_accepted,
    (spec _).mp emptyInstance_accepted, (spec _).mp emptyInstrInstance_accepted,
    ?_, ?_, ?_, ?_⟩
  · intro w hw h
    have ha := (spec _).mpr ⟨w, hw, h⟩
    rw [tightInstance_rejected] at ha
    exact Bool.false_ne_true ha
  · intro w hw h
    have ha := (spec _).mpr ⟨w, hw, h⟩
    simp [microcodeBitOptimizationDec, decode_noncanonDupRaw, WellFormed] at ha
  · intro w hw h
    have ha := (spec _).mpr ⟨w, hw, h⟩
    simp [zeroBudgetRaw, microcodeBitOptimizationDec, bitDecode_bitEncode, WellFormed] at ha
  · intro w hw h
    have dec : bitDecode (α := MicrocodeBitOptimizationInstance) truncatedRaw = none := rfl
    have ha := (spec _).mpr ⟨w, hw, h⟩
    simp [microcodeBitOptimizationDec, dec] at ha

end CSLibExtTest.Complexity.NPComplete.MicrocodeBitOptimizationMemNP
