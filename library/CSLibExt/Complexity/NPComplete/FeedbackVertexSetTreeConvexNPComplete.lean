/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvexHardness

/-!
# FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

/-- **FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS is NP-complete.** The decision problem
on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET. C. Wang, T. Liu, W.
Jiang and K. Xu, "Feedback vertex sets on tree convex bipartite graphs", Combinatorial
Optimization and Applications (COCOA 2012), Lecture Notes in Computer Science 7402 (2012), 95-102,
doi:10.1007/978-3-642-31770-5_9. W. Jiang, T. Liu, T. Ren and K. Xu, "Two hardness results on
feedback vertex sets", Frontiers in Algorithmics and Algorithmic Aspects in Information and
Management (FAW-AAIM 2011), Lecture Notes in Computer Science 6681 (2011), 233-243,
doi:10.1007/978-3-642-21204-8_26. ISGCI (Information System on Graph Classes and their
Inclusions), class tree convex (gc_1150), problem Feedback vertex set. -/
public theorem feedbackVertexSetTreeConvex_npComplete :
    Cslib.Complexity.NPComplete feedbackVertexSetTreeConvexDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetTreeConvex_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feedbackVertexSetTreeConvex)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex
