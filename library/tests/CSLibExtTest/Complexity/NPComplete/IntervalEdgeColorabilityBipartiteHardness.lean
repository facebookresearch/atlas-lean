/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteHardness
import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteIntervalEdgeColorabilityBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# NP-completeness and boundary cases for bipartite interval edge-colorability
-/

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

example : NPComplete intervalEdgeColorabilityBipartiteDec :=
  ⟨intervalEdgeColorabilityBipartite_mem_NP,
    NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_intervalEdgeColorabilityBipartite⟩

-- One map handles the empty conjunction, an empty clause, and a failed decode.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    intervalEdgeColorabilityBipartiteDec (f (encodeCNF [])) = true ∧
    intervalEdgeColorabilityBipartiteDec (f (encodeCNF [[]])) = false ∧
    intervalEdgeColorabilityBipartiteDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_intervalEdgeColorabilityBipartite
  refine ⟨f, hp, ?_⟩
  simp only [← hf, satDec_encodeCNF, Bool.eq_false_iff]
  refine ⟨⟨fun _ => true, by simp⟩, ?_, ?_⟩
  · simp [satDec_encodeCNF, CNFSat]
  · simp [satDec_of_decodeCNF_eq_none (x := [true]) rfl]
