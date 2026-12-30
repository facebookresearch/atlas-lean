/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesClawFreeSatDecPolyManyOneRedPartitionIntoCliquesClawFree
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to claw-free clique partition

One polynomial-time map accepts the image of a satisfiable formula and rejects the images
of a contradictory formula and a malformed bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PartitionIntoCliquesClawFreeSatDecPolyManyOneRedPartitionIntoCliquesClawFree

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree
open MetaMathlibExt.ComplexityTheory

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, true)]]
private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    partitionIntoCliquesClawFreeDec (reduce (encodeCNF satisfiable)) = true ∧
    partitionIntoCliquesClawFreeDec (reduce (encodeCNF contradictory)) = false ∧
    partitionIntoCliquesClawFreeDec (reduce [true]) = false := by
  obtain ⟨reduce, hpoly, hred⟩ := satDec_polyManyOneRed_partitionIntoCliquesClawFree
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hred]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF satisfiable).mpr
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp [satisfiable] at hC
    rcases hC with rfl | rfl <;> exact ⟨0, true, by simp, rfl⟩
  · rw [← hred, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hb, ht⟩ := hv [(0, true)] (by simp [contradictory])
    obtain ⟨y, d, hd, hf⟩ := hv [(0, false)] (by simp [contradictory])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hb)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hd)
    cases ht.symm.trans hf
  · rw [← hred, satDec]
    split
    · rename_i h
      obtain ⟨φ, hφ, -⟩ := h
      have hd := congrArg decodeCNF hφ
      have hnone : decodeCNF [true] = none := by decide
      rw [decodeCNF_encodeCNF, hnone] at hd
      cases hd
    · rfl

end PartitionIntoCliquesClawFreeSatDecPolyManyOneRedPartitionIntoCliquesClawFree
end CSLibExtTest.Complexity.NPComplete
