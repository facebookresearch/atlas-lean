/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UpperDomination
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Satisfiable and contradictory unit clauses under the reduction -/

namespace CSLibExtTest.Complexity.NPComplete.UpperDomination

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.UpperDomination

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    upperDominationDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    upperDominationDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    upperDominationDec (f (encodeCNF [])) = true ∧ upperDominationDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_upperDomination
  refine ⟨f, hp, ?_, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun i => decide (i = 0), by simp⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.UpperDomination
