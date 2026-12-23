/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT inputs for the reduction to multiprocessor-task jobs with chains -/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

/-- One polynomial-time map distinguishes the empty formula from a formula with an empty
clause, and rejects an unterminated length prefix. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec (f (encodeCNF [])) = true ∧
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec (f (encodeCNF [[]])) = false ∧
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_unitMultiprocessorTaskJobShopChainsCompletionTime
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨_, _, h, _⟩ := ha [] (by simp)
    simp at h
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
