/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetTwoDirHardness
import CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to independent set on 2-DIR graphs -/

namespace CSLibExtTest.Complexity.NPComplete.IndependentSetTwoDirHardness

open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open IndependentSetTwoDir
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph)

/-- One polynomial map accepts the empty conjunction and rejects both an empty clause
and a truncated clause count. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    independentSetTwoDirDec (f (encodeCNF [])) = true ∧
    independentSetTwoDirDec (f (encodeCNF [[]])) = false ∧
    independentSetTwoDirDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_independentSetTwoDir
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨_, hs⟩ := (satDec_encodeCNF _).mp hsat
    simpa using hs [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

/-- Collinear and perpendicular endpoint contacts give a path with independent ends. -/
example : independentSetTwoDirDec
    (bitEncode ((3, [(0, 1), (2, 1)], 2) : TriangleFreeIndependentSetInstance)) = true := by
  simp only [independentSetTwoDirDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, by decide, by decide⟩, {0, 2}, by decide, ?_⟩
  · unfold TwoDirRecognition.WellFormed
    decide
  · let P : Fin 3 → (ℕ × ℕ) × (ℕ × ℕ) := fun v =>
      if v = 2 then ((2, 0), (2, 1)) else ((v.val, 0), (v.val + 1, 0))
    apply TwoDirRecognition.isTwoDir_of_gridSegments P
    · simp only [Prod.lt_iff]
      decide +revert
    · simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
        Set.Icc_inter_Icc, Set.nonempty_Icc]
      decide +revert
  · simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide

/-- The default output for a failed grid decode is rejected. -/
example : independentSetTwoDirDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.IndependentSetTwoDirHardness
