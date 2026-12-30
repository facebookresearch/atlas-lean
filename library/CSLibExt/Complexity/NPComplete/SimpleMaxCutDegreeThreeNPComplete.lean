/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM CUT ON GRAPHS OF MAXIMUM DEGREE 3 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree

/-- **MAXIMUM CUT ON GRAPHS OF MAXIMUM DEGREE 3 is NP-complete.** The following problem belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction: given a
graph in which no vertex has degree exceeding 3 and a positive integer `K`, can the vertices be
split into two sets with at least `K` edges between them?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment. M. Yannakakis, "Node- and
edge-deletion NP-complete problems", Proc. 10th Annual ACM Symposium on Theory of Computing (1978),
253-264, doi:10.1145/800133.804355. -/
public theorem simpleMaxCutDegreeThree_npComplete :
    Cslib.Complexity.NPComplete simpleMaxCutDegreeThreeDec :=
  Cslib.Complexity.NPComplete.mk simpleMaxCutDegreeThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simpleMaxCutDegreeThree)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
