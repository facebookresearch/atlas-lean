/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PureNashGraphicalGamesSatDecPolyManyOneRedPureNashGraphicalGames
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Testing the reduction on unit clauses and malformed input
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pureNashGraphicalGamesDec (f (encodeCNF [[(7, true)]])) = true ∧
    pureNashGraphicalGamesDec (f (encodeCNF [[(7, true)], [(7, false)]])) = false ∧
    pureNashGraphicalGamesDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pureNashGraphicalGames
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  have ht := hv [(7, true)] (by simp)
  have hf' := hv [(7, false)] (by simp)
  simp at ht hf'
  simp [ht] at hf'
