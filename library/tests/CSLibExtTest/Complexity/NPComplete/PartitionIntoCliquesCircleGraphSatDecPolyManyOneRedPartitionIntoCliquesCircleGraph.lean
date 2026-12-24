/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraphSatDecPolyManyOneRedPartitionIntoCliquesCircleGraph
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to partition into cliques on circle graphs -/

namespace CSLibExtTest.Complexity.NPComplete

namespace PartitionIntoCliquesCircleGraphSatDecPolyManyOneRedPartitionIntoCliquesCircleGraph

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraph

private def yesFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]
private def noFormula : CNF := [[(0, true), (1, false)], [(0, false)], [(1, true)]]

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    partitionIntoCliquesCircleGraphDec (f (encodeCNF yesFormula)) = true ∧
    partitionIntoCliquesCircleGraphDec (f (encodeCNF noFormula)) = false ∧
    partitionIntoCliquesCircleGraphDec (f [false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoCliquesCircleGraph
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp [yesFormula] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hx : v 0 = false := by
      obtain ⟨x, b, h, he⟩ := hv [(0, false)] (by simp [noFormula])
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact he
    have hy : v 1 = true := by
      obtain ⟨x, b, h, he⟩ := hv [(1, true)] (by simp [noFormula])
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact he
    obtain ⟨x, b, h, he⟩ := hv [(0, true), (1, false)] (by simp [noFormula])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hx] at he
    · simp [hy] at he
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end PartitionIntoCliquesCircleGraphSatDecPolyManyOneRedPartitionIntoCliquesCircleGraph

end CSLibExtTest.Complexity.NPComplete
