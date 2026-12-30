/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StringBarcodingMemNP
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for STRING BARCODING

Check the probe budget, the set and alphabet constraints, and the distinction between an
empty conjunction, an empty clause and an undecodable SAT input.
-/

namespace CSLibExtTest.Complexity.NPComplete.StringBarcoding

open MetaMathlibExt.Complexity.NPComplete.StringBarcoding MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : StringBarcodingFeasible (1, [[], [0]], 1) := by
  refine ⟨{[0]}, by simp, by simp, ?_⟩
  intro v hv w hw hne
  refine ⟨[0], by simp, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

example : ¬ StringBarcodingFeasible (1, [[], [0]], 0) := by
  rintro ⟨P, hP, _, h⟩
  have hz : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
  obtain ⟨π, hπ, _⟩ := h [] (by simp) [0] (by simp) (by simp)
  simp [hz] at hπ

example :
    stringBarcodingDec (bitEncode ((1, [[0], [0]], 2) : StringBarcodingInstance)) = false := by
  simp [stringBarcodingDec, WellFormed]

example :
    stringBarcodingDec (bitEncode ((1, [[1]], 0) : StringBarcodingInstance)) = false := by
  simp [stringBarcodingDec, WellFormed]

example : stringBarcodingDec ∈ Cslib.Complexity.NP := stringBarcoding_mem_NP

-- The two words have different raw frames but decode to the same singleton.
example :
    let x := delimit (bitEncode (3 : ℕ)) ++
      (delimit (delimit (delimit [false]) ++ delimit (delimit [false, true])) ++ bitEncode (1 : ℕ))
    stringBarcodingDec x = false := by
  intro x
  have hx : bitDecode (α := StringBarcodingInstance) x = some (3, [[2], [2]], 1) := by
    unfold x
    decide
  simp [stringBarcodingDec, hx, WellFormed]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    stringBarcodingDec (f (encodeCNF [])) = true ∧
    stringBarcodingDec (f (encodeCNF [[]])) = false ∧ stringBarcodingDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_stringBarcoding
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, h, _⟩ := hv [] (by simp)
    simp at h
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.StringBarcoding
