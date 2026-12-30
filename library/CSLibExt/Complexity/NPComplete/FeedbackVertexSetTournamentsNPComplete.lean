/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsMemNP
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsVertexCoverDecPolyManyOneRedFeedbackVertexSetTournaments

/-!
# FEEDBACK VERTEX SET is NP-complete on tournaments
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments

/-- **FEEDBACK VERTEX SET is NP-complete on tournaments.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET. E. Speckenmeyer, "On
feedback problems in digraphs", in *Graph-Theoretic Concepts in Computer Science (WG '89)*,
Lecture Notes in Computer Science 411, Springer (1990), 218-231, doi:10.1007/3-540-52292-1_16. M.
Mnich, V. Vassilevska Williams and L. A. Végh, "A 7/3-approximation for feedback vertex sets in
tournaments", 24th Annual European Symposium on Algorithms (ESA 2016), LIPIcs 57 (2016),
67:1-67:14, doi:10.4230/LIPIcs.ESA.2016.67 (arXiv:1511.01137), Section 1. -/
public theorem feedbackVertexSetTournaments_npComplete :
    Cslib.Complexity.NPComplete feedbackVertexSetTournamentsDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetTournaments_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec_npComplete.2
      vertexCoverDec_polyManyOneRed_feedbackVertexSetTournaments)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments
