/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NQueensCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT instances reduced to N-QUEENS COMPLETION

The same reduction sends a satisfiable formula to an accepted board and contradictory
unit clauses to a rejected board. It also rejects a string with an incomplete formula code.
-/

namespace CSLibExtTest.Complexity.NPComplete.NQueensCompletion

open MetaMathlibExt.Complexity.NPComplete.NQueensCompletion
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    nQueensCompletionDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    nQueensCompletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    nQueensCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_nQueensCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← he]
  · apply (satDec_encodeCNF _).2
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, h⟩
    have unit (b : Bool) : v 0 = b := by
      obtain ⟨x, c, hm, hv⟩ := h [(0, b)] (by cases b <;> simp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact hv
    exact Bool.noConfusion ((unit true).symm.trans (unit false))
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.NQueensCompletion
