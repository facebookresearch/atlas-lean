/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CreekHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! Check that one reduction handles an empty formula, an empty clause, and invalid input. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Creek

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    creekDec (f (encodeCNF [])) = true ∧ creekDec (f (encodeCNF [[]])) = false ∧
    creekDec (f []) = false := by
  obtain ⟨f, hf, e⟩ := satDec_polyManyOneRed_creek
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← e, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← e, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← e]
    exact satDec_of_decodeCNF_eq_none rfl
