/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoHardness
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoMemNP

/-!
# FEEDBACK VERTEX SET is NP-complete on digraphs with in- and out-degree at most 2
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

/-- **FEEDBACK VERTEX SET is NP-complete on digraphs with in- and out-degree at most 2.** The
decision problem on bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET, pp. 191-192. T. Bai, Y.
Cao and M. Xiao, "Feedback set problems on bounded-degree (planar) graphs", Computing and
Combinatorics (COCOON 2026), Lecture Notes in Computer Science, Springer (2026), 437-450,
doi:10.1007/978-981-92-3309-0_33; numbering from the full version, arXiv:2605.11407 (2026),
Corollary 3. -/
public theorem feedbackVertexSetDirectedDegreeTwo_npComplete :
    Cslib.Complexity.NPComplete feedbackVertexSetDirectedDegreeTwoDec :=
  Cslib.Complexity.NPComplete.mk feedbackVertexSetDirectedDegreeTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feedbackVertexSetDirectedDegreeTwo)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
