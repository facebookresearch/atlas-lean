/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexMemNP
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexSatDecPolyManyOneRedFeedbackVertexSetStarConvex

/-!
# FEEDBACK VERTEX SET ON STAR CONVEX BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

/-- **FEEDBACK VERTEX SET ON STAR CONVEX BIPARTITE GRAPHS is NP-complete.** The decision problem
on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: W. Jiang, T. Liu, T. Ren and K. Xu, "Two hardness results on feedback vertex sets",
Frontiers in Algorithmics and Algorithmic Aspects in Information and Management (FAW-AAIM 2011),
Lecture Notes in Computer Science 6681 (2011), 233-243, doi:10.1007/978-3-642-21204-8_26. M. R.
Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET (undirected version in the comment). ISGCI
(https://www.graphclasses.org/classes/gc_1151.html), problem "Feedback vertex set" on star convex
graphs. -/
public theorem feedbackVertexSetStarConvex_npComplete :
    Cslib.Complexity.NPComplete feedbackVertexSetStarConvexDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetStarConvex_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feedbackVertexSetStarConvex)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
