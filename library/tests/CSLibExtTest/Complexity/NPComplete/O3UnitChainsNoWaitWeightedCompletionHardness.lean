/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to no-wait open-shop weighted completion
-/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion

example : Cslib.Complexity.NPHard o3UnitChainsNoWaitWeightedCompletionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_o3UnitChainsNoWaitWeightedCompletion

-- One and the same reduction handles an empty conjunction, an empty clause and malformed input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o3UnitChainsNoWaitWeightedCompletionDec (f (encodeCNF [])) = true ∧
    o3UnitChainsNoWaitWeightedCompletionDec (f (encodeCNF [[]])) = false ∧
    o3UnitChainsNoWaitWeightedCompletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o3UnitChainsNoWaitWeightedCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨_, hs⟩ := (satDec_encodeCNF _).mp hsat
    obtain ⟨_, _, hm, _⟩ := hs [] (by simp)
    contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionHardness
