/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphHardness
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction to edge digraphs

The same map must handle formulas and failed parses. Its hardness conclusion combines with
membership for the very same decision problem.
-/

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ, feedbackVertexSetEdgeDigraphDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → feedbackVertexSetEdgeDigraphDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackVertexSetEdgeDigraph
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · rw [← h, satDec_of_decodeCNF_eq_none hx]

example : Cslib.Complexity.NPComplete feedbackVertexSetEdgeDigraphDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetEdgeDigraph_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_feedbackVertexSetEdgeDigraph)
