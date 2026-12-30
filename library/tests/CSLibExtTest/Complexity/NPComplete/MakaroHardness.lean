/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MakaroHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The same reduction handles empty clauses, repeated literals and malformed inputs. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Makaro

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    makaroDec (f (encodeCNF [])) = true ∧
    makaroDec (f (encodeCNF [[(3, false), (3, false)]])) = true ∧
    makaroDec (f (encodeCNF [[]])) = false ∧ makaroDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_makaro
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
