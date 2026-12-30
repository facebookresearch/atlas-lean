/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteMemNP
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteSatDecPolyManyOneRedFeedbackVertexSetPerfectEliminationBipartite

/-!
# FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite

/-- **FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET. T. Liu, "Restricted
bipartite graphs: comparison and hardness results", Algorithmic Aspects in Information and
Management (AAIM 2014), Lecture Notes in Computer Science 8546 (2014), 241-252,
doi:10.1007/978-3-319-07956-1_22. M. C. Golumbic and C. F. Goss, "Perfect elimination and chordal
bipartite graphs", Journal of Graph Theory 2 (1978), 155-163, doi:10.1002/jgt.3190020209 (the
graph class). ISGCI (Information System on Graph Classes and their Inclusions), class perfect
elimination bipartite (gc_122), problem Feedback vertex set. -/
public theorem feedbackVertexSetPerfectEliminationBipartite_npComplete :
    Cslib.Complexity.NPComplete feedbackVertexSetPerfectEliminationBipartiteDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetPerfectEliminationBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feedbackVertexSetPerfectEliminationBipartite)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
