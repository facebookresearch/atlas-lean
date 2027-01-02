/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexDefs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Testing the reduction from SAT to tree convex feedback vertex set
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTreeConvexHardness

open Cslib.Complexity.CookLevin.Hardness (satDec_npHard)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Cslib.CookLevin (encodeCNF)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
  (feedbackVertexSetStarConvexDec)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

-- Together with membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete feedbackVertexSetTreeConvexDec :=
  .mk feedbackVertexSetTreeConvex_mem_NP
    (.of_polyManyOneRed satDec_npHard satDec_polyManyOneRed_feedbackVertexSetTreeConvex)

-- The images of a satisfiable formula, of a contradictory one and of a string that encodes no
-- formula get the right answers.
example : ∃ f : List Bool → List Bool,
    feedbackVertexSetTreeConvexDec (f (encodeCNF [[(0, false), (1, true)], [(0, true)]])) = true ∧
    feedbackVertexSetTreeConvexDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    feedbackVertexSetTreeConvexDec (f [true, true]) = false := by
  obtain ⟨f, -, hf⟩ := satDec_polyManyOneRed_feedbackVertexSetTreeConvex
  refine ⟨f, ?_, ?_, (hf _).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩
  · exact (hf _).symm.trans ((satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩)
  · refine (hf _).symm.trans (Bool.eq_false_iff.mpr fun h => ?_)
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    simp at hv

-- One isolated vertex and the bound zero: the tree convex problem accepts, while the star convex
-- problem needs a positive bound and rejects. So the identity is no reduction between the two.
example : feedbackVertexSetTreeConvexDec (bitEncode ((1, [], 0) : FeedbackVertexSetInstance)) =
    true := by
  simp only [feedbackVertexSetTreeConvexDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [FeedbackVertexSet.WellFormed], Set.univ, ⟨disjoint_compl_right, ?_⟩, _,
    SimpleGraph.isTree_starGraph ⟨0, trivial⟩, fun y hy => (hy trivial).elim⟩,
    ∅, Nat.zero_le _, .of_subsingleton⟩
  exact fun u v h => (h.ne (Subsingleton.elim u v)).elim

example : feedbackVertexSetStarConvexDec (bitEncode ((1, [], 0) : FeedbackVertexSetInstance)) =
    false := by
  simp only [feedbackVertexSetStarConvexDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => lt_irrefl 0 h.1.2.2

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetTreeConvexHardness
