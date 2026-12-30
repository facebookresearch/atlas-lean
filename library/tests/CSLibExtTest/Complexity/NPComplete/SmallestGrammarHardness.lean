/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SmallestGrammarHardness
import CSLibExt.Complexity.NPComplete.SmallestGrammarMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # The reduction from SAT to SMALLEST GRAMMAR, and NP-completeness -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

example : Cslib.Complexity.NPComplete smallestGrammarDec :=
  .mk smallestGrammar_mem_NP (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_smallestGrammar)

-- One map serves a satisfiable formula, two opposing unit clauses, an empty clause and a bit
-- string that encodes no formula.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    smallestGrammarDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    smallestGrammarDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    smallestGrammarDec (f (encodeCNF [[]])) = false ∧ smallestGrammarDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_smallestGrammar
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec_encodeCNF, satDec_of_decodeCNF_eq_none (x := [true]) rfl,
    Bool.eq_false_iff, ne_eq, and_true]
  refine ⟨⟨fun n => n == 1, by simp⟩, ?_, ?_⟩ <;> exact fun ⟨v, hv⟩ => by simp at hv
