/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Hardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! The same reduction must distinguish an empty formula, an empty clause and a missing code. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumDisjunctiveNormalFormDec (f (encodeCNF [])) = true ∧
    minimumDisjunctiveNormalFormDec (f (encodeCNF [[]])) = false ∧
    minimumDisjunctiveNormalFormDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_minimumDisjunctiveNormalForm
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl
