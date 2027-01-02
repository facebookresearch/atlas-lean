/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction to planar four-cycle partitions

The empty conjunction is true, whereas a single empty clause and an undecodable input
are rejected. The same polynomial-time map must handle all three cases.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : Cslib.Complexity.PolyManyOneRed satDec partitionIntoFourCyclesPlanarDec :=
  satDec_polyManyOneRed_partitionIntoFourCyclesPlanar

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoFourCyclesPlanarDec (f (encodeCNF [])) = true ∧
    partitionIntoFourCyclesPlanarDec (f (encodeCNF [[]])) = false ∧
    partitionIntoFourCyclesPlanarDec (f [true]) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_partitionIntoFourCyclesPlanar
  refine ⟨f, hp, ?_, ?_, ?_⟩ <;> rw [← he]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, fun _ h => by simp at h⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
    simp at hm
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness
