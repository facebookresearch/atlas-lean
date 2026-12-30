/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ArrayPartitionSatDecPolyManyOneRedArrayPartition
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to ARRAY PARTITION -/

namespace CSLibExtTest.Complexity.NPComplete.ArrayPartitionSatDecPolyManyOneRedArrayPartition

open Cslib.Complexity Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.ArrayPartition

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false), (1, true)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    arrayPartitionDec (f (encodeCNF satisfiable)) = true ∧
    arrayPartitionDec (f (encodeCNF contradictory)) = false ∧
    arrayPartitionDec (f (encodeCNF satisfiable ++ [true])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_arrayPartition
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    intro ⟨v, hv⟩
    have h₀ : v 0 = true := by simpa using hv [(0, true)] (by simp [contradictory])
    have h₁ : v 1 = false := by simpa using hv [(1, false)] (by simp [contradictory])
    obtain ⟨i, b, hm, he⟩ := hv [(0, false), (1, true)] (by simp [contradictory])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h₀] at he
    · simp [h₁] at he
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by
      simp [decodeCNF, decodeCNFAux_encodeCNF_append])

end CSLibExtTest.Complexity.NPComplete.ArrayPartitionSatDecPolyManyOneRedArrayPartition
