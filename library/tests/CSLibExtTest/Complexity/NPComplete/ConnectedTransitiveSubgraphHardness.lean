/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for the reduction from SAT to connected transitive subgraphs -/

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

-- The empty conjunction is true. An empty clause makes the conjunction false, and a
-- trailing bit after a complete formula is not an encoding at all.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    connectedTransitiveSubgraphDec (f (encodeCNF [])) = true ∧
    connectedTransitiveSubgraphDec (f (encodeCNF [[]])) = false ∧
    connectedTransitiveSubgraphDec (f (encodeCNF [] ++ [true])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_connectedTransitiveSubgraph
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, h⟩
    obtain ⟨_, _, hmem, _⟩ := h [] (by simp)
    simp at hmem
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl
