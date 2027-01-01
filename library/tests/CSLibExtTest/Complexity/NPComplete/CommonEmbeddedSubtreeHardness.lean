/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CommonEmbeddedSubtreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The reduction on empty, contradictory, and malformed SAT instances -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    commonEmbeddedSubtreeDec (f (encodeCNF [])) = true ∧
    commonEmbeddedSubtreeDec (f (encodeCNF [[]])) = false ∧
    commonEmbeddedSubtreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    commonEmbeddedSubtreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_commonEmbeddedSubtree
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)
