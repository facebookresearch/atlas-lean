/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreePartitionIntoCliquesLineGraphTriangleFreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for SAT hardness of clique partition on line graphs of triangle-free graphs -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.NPComplete partitionIntoCliquesLineGraphTriangleFreeDec :=
  ⟨partitionIntoCliquesLineGraphTriangleFree_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_partitionIntoCliquesLineGraphTriangleFree⟩

-- One map handles the empty conjunction, two ways of grouping opposite literals,
-- and the empty conjunction with an extra trailing bit.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoCliquesLineGraphTriangleFreeDec (f (encodeCNF [])) = true ∧
    partitionIntoCliquesLineGraphTriangleFreeDec (f (encodeCNF [[(0, true), (0, false)]])) = true ∧
    partitionIntoCliquesLineGraphTriangleFreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) =
      false ∧
    partitionIntoCliquesLineGraphTriangleFreeDec (f [false, false]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_partitionIntoCliquesLineGraphTriangleFree
  refine ⟨f, hp, ?_⟩
  simp only [← hf, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ⟨fun _ => true, by simp⟩, ?_,
    satDec_of_decodeCNF_eq_none rfl⟩
  rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
  simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeHardness
