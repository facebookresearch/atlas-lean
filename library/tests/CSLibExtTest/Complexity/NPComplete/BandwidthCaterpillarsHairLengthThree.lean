/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
import CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# BANDWIDTH for caterpillars with hairs of length at most 3: hardness tests

The reduction from SAT transfers NP-hardness, and with membership in NP it gives
NP-completeness. One reduction sends a satisfiable formula to a caterpillar of small bandwidth,
an unsatisfiable formula to an instance that is not one, and a bit string that encodes no formula
to an instance that is not one either.
-/

namespace CSLibExtTest.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard bandwidthCaterpillarsHairLengthThreeDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_bandwidthCaterpillarsHairLengthThree

-- Membership in NP and hardness.
example : NPComplete bandwidthCaterpillarsHairLengthThreeDec :=
  NPComplete.mk bandwidthCaterpillarsHairLengthThree_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_bandwidthCaterpillarsHairLengthThree)

-- The formula `(x₂ ∨ x₇) ∧ ¬x₂` is satisfiable, the formula `(x₂ ∨ x₇) ∧ ¬x₂ ∧ ¬x₇` is not, and
-- `[true]` encodes no formula: the reduction keeps these answers.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    bandwidthCaterpillarsHairLengthThreeDec
      (f (encodeCNF [[(2, true), (7, true)], [(2, false)]])) = true ∧
    bandwidthCaterpillarsHairLengthThreeDec
      (f (encodeCNF [[(2, true), (7, true)], [(2, false)], [(7, false)]])) = false ∧
    bandwidthCaterpillarsHairLengthThreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bandwidthCaterpillarsHairLengthThree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 7), fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨7, true, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have disj := hv [(2, true), (7, true)] (by simp)
    have left := hv [(2, false)] (by simp)
    have right := hv [(7, false)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at left right disj
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := left
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₇⟩ := right
    obtain ⟨x, b, hm, he⟩ := disj
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h₂] at he
    · simp [h₇] at he
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
