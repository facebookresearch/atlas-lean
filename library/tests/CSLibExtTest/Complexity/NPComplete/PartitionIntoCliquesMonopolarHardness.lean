/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for SAT hardness of clique partition on monopolar graphs -/

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques (PartitionIntoCliquesInstance)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- Neither the parser's failure string nor the zero-budget fallback is accepted. -/
example : partitionIntoCliquesMonopolarDec [] = false ∧
    partitionIntoCliquesMonopolarDec (bitEncode ((0, [], 0) : PartitionIntoCliquesInstance)) =
      false := by
  refine ⟨rfl, ?_⟩
  rw [Bool.eq_false_iff, Ne]
  simp only [partitionIntoCliquesMonopolarDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact fun h => Nat.lt_irrefl 0 h.1.1.2.1

/-- One map handles an empty conjunction, an empty clause, and an invalid encoding. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoCliquesMonopolarDec (f (encodeCNF [])) = true ∧
    partitionIntoCliquesMonopolarDec (f (encodeCNF [[]])) = false ∧
    partitionIntoCliquesMonopolarDec (f [false, false]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_partitionIntoCliquesMonopolar
  refine ⟨f, hp, ?_⟩
  simp only [← hf, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
  simp [CNFSat]
