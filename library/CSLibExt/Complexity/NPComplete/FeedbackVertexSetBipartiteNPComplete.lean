/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteSatDecPolyManyOneRedFeedbackVertexSetBipartite

/-!
# FEEDBACK VERTEX SET ON BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

/-- **FEEDBACK VERTEX SET ON BIPARTITE GRAPHS is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET. A. Brandstädt, S.
Brito, S. Klein, L. T. Nogueira and F. Protti, "Cycle transversals in perfect graphs and
cographs", Theoretical Computer Science 469 (2013), 15-23, doi:10.1016/j.tcs.2012.10.030. -/
public theorem feedbackVertexSetBipartite_npComplete :
    Cslib.Complexity.NPComplete feedbackVertexSetBipartiteDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feedbackVertexSetBipartite)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
