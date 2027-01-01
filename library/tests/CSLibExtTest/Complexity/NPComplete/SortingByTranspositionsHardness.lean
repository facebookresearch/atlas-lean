/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SortingByTranspositionsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the reduction to sorting by transpositions -/

namespace MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary

-- The same polynomial map must handle an empty formula, an empty clause and a truncated code.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    sortingByTranspositionsDec (f (encodeCNF [])) = true ∧
    sortingByTranspositionsDec (f (encodeCNF [[]])) = false ∧
    sortingByTranspositionsDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_sortingByTranspositions
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by rfl)

end MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
