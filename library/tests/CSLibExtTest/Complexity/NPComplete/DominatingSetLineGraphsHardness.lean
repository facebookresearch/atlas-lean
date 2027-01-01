/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetLineGraphsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to DOMINATING SET on line graphs

A single polynomial-time map must work for the empty conjunction, a unit clause,
an empty clause and truncated input. The empty conjunction and the empty bit string
are different inputs: only the former has a satisfying assignment.
-/

open MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    dominatingSetLineGraphsDec (f (encodeCNF [])) = true ∧
    dominatingSetLineGraphsDec (f (encodeCNF [[(0, false)]])) = true ∧
    dominatingSetLineGraphsDec (f (encodeCNF [[]])) = false ∧
    dominatingSetLineGraphsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dominatingSetLineGraphs
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ⟨fun _ => false, ?_⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  · intro C hC
    obtain rfl := List.mem_singleton.mp hC
    exact ⟨0, false, List.mem_singleton_self _, rfl⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, hmem, _⟩ := hv [] (List.mem_singleton_self _)
    exact List.not_mem_nil hmem
