/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InferredAutomatonDefs

/-! # Boundary cases for binary DFA consistency -/

open MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomaton
open MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
open MetaMathlibExt.BitstringEncoding

example : consistentFiniteAutomatonBinaryDec [] = false := rfl

example : consistentFiniteAutomatonBinaryDec
    (bitEncode (([], [], 0) : ConsistentFiniteAutomatonBinaryInstance)) = false := by
  classical
  simp [consistentFiniteAutomatonBinaryDec, withBinaryAlphabet, WellFormed]

example : consistentFiniteAutomatonBinaryDec
    (bitEncode (([], [[2]], 1) : ConsistentFiniteAutomatonBinaryInstance)) = false := by
  classical
  simp [consistentFiniteAutomatonBinaryDec, withBinaryAlphabet, WellFormed]

example : consistentFiniteAutomatonBinaryDec
    (bitEncode (([[]], [[]], 2) : ConsistentFiniteAutomatonBinaryInstance)) = false := by
  classical
  simp only [consistentFiniteAutomatonBinaryDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, A, yes, no⟩
  exact no [] (by simp [withBinaryAlphabet]) (yes [] (by simp [withBinaryAlphabet]))

example : consistentFiniteAutomatonBinaryDec
    (bitEncode (([[1]], [[0]], 2) : ConsistentFiniteAutomatonBinaryInstance)) = true := by
  classical
  simp only [consistentFiniteAutomatonBinaryDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ?_⟩
  let A : DFA (Fin 2) (Fin 2) := ⟨fun _ a => a, 0, {1}⟩
  have inj : Function.Injective (List.map (@Fin.val 2)) :=
    List.map_injective_iff.mpr Fin.val_injective
  refine ⟨A, ?_, ?_⟩
  · intro w hw
    have h : w = [1] := inj (List.mem_singleton.mp hw)
    rw [h]
    exact Set.mem_singleton _
  · intro w hw
    have h : w = [0] := inj (List.mem_singleton.mp hw)
    rw [h]
    exact (by decide : (0 : Fin 2) ≠ 1)
