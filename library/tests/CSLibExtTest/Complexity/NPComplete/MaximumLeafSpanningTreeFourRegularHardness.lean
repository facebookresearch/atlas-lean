/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularHardness
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction to maximum leaf spanning tree on four-regular graphs
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

-- The reduction supplies the missing direction of NP-completeness for the same language.
example : NPComplete maximumLeafSpanningTreeFourRegularDec :=
  NPComplete.mk maximumLeafSpanningTreeFourRegular_mem_NP
    (NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumLeafSpanningTreeFourRegular)

-- One polynomial-time map must handle a repeated literal, its negation in a second clause,
-- the empty conjunction, and a string that fails to decode.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    maximumLeafSpanningTreeFourRegularDec (f (encodeCNF [[(0, true), (0, true)]])) = true ∧
    maximumLeafSpanningTreeFourRegularDec
      (f (encodeCNF [[(0, true), (0, true)], [(0, false)]])) = false ∧
    maximumLeafSpanningTreeFourRegularDec (f (encodeCNF [])) = true ∧
    maximumLeafSpanningTreeFourRegularDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumLeafSpanningTreeFourRegular
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
