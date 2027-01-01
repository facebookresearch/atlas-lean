/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

open Cslib.Complexity
open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

-- The reduction uses the bitstring SAT language and the same open shop as the verifier.
example : NPHard multiprocessorTaskOpenShopChainsWeightedCompletionDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsWeightedCompletion

example : NPComplete multiprocessorTaskOpenShopChainsWeightedCompletionDec :=
  NPComplete.mk multiprocessorTaskOpenShopChainsWeightedCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsWeightedCompletion)

-- The empty conjunction, a single empty clause and a malformed input use the very same map.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multiprocessorTaskOpenShopChainsWeightedCompletionDec (f (encodeCNF [])) = true ∧
    multiprocessorTaskOpenShopChainsWeightedCompletionDec (f (encodeCNF [[]])) = false ∧
    multiprocessorTaskOpenShopChainsWeightedCompletionDec (f [true]) = false := by
  obtain ⟨f,hf,h⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsWeightedCompletion
  refine ⟨f,hf,?_,?_,?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hsat⟩
    simpa using hsat [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
