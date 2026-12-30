/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartition
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to k-CAPACITATED TREE PARTITION
-/

namespace CSLibExtTest.Complexity.NPComplete.KCapacitatedTreePartition

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition

private def satisfiable : CNF := [[(0, true)], [(1, false), (0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    kCapacitatedTreePartitionDec (reduce (encodeCNF satisfiable)) = true ∧
    kCapacitatedTreePartitionDec (reduce (encodeCNF contradictory)) = false ∧
    ∀ x, decodeCNF x = none → kCapacitatedTreePartitionDec (reduce x) = false := by
  obtain ⟨reduce, hpoly, h⟩ := satDec_polyManyOneRed_kCapacitatedTreePartition
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 0), fun C hC => ?_⟩
    have hC' : C = [(0, true)] ∨ C = [(1, false), (0, false)] := by
      simpa [satisfiable] using hC
    rcases hC' with rfl | rfl
    · exact ⟨0, true, by decide⟩
    · exact ⟨1, false, by decide⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp [contradictory])
    have hf := hv [(0, false)] (by simp [contradictory])
    have ht' : v 0 = true := by simpa using ht
    have hf' : v 0 = false := by simpa using hf
    rw [ht'] at hf'
    cases hf'
  · intro x hx
    rw [← h]
    exact satDec_of_decodeCNF_eq_none hx

end CSLibExtTest.Complexity.NPComplete.KCapacitatedTreePartition
