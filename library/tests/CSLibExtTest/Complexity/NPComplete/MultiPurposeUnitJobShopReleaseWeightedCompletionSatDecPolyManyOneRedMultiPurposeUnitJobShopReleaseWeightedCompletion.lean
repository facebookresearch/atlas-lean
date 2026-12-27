/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionSatDecPolyManyOneRedMultiPurposeUnitJobShopReleaseWeightedCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to weighted completion time with release dates -/

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiPurposeUnitJobShopReleaseWeightedCompletionDec (f (encodeCNF [])) = true ∧
    multiPurposeUnitJobShopReleaseWeightedCompletionDec (f (encodeCNF [[]])) = false ∧
    multiPurposeUnitJobShopReleaseWeightedCompletionDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    multiPurposeUnitJobShopReleaseWeightedCompletionDec
      (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    multiPurposeUnitJobShopReleaseWeightedCompletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiPurposeUnitJobShopReleaseWeightedCompletion
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 1), ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(1, true)] (by simp)
    have hn := hv [(1, false)] (by simp)
    simp at hp hn
    exact Bool.noConfusion (hp.symm.trans hn)
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, eq, _⟩
    have := encodeCNF_length φ
    rw [eq, List.length_nil] at this
    omega
