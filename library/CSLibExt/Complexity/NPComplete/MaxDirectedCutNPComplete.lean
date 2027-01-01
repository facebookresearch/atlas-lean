/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxDirectedCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaxDirectedCutHardness
import CSLibExt.Complexity.NPComplete.MaxDirectedCutMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAX DIRECTED CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

/-- **MAX DIRECTED CUT is NP-complete.** The following problem belongs to NP, and every decision
problem in NP reduces to it by a polynomial-time many-one reduction: given a directed graph without
loops and a positive integer `K`, can the vertices be split into sets `V₁` and `V₂` with at least
`K` arcs from `V₁` to `V₂`?

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition
(2000), problem MAXIMUM DIRECTED CUT (decision version). J. Håstad, "Some optimal inapproximability
results", Journal of the ACM 48(4) (2001), 798-859, doi:10.1145/502090.502098 (Definition 2.7 and
Theorem 8.3 in the author's version). M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified
NP-complete graph problems", Theoretical Computer Science 1(3) (1976), 237-267,
doi:10.1016/0304-3975(76)90059-1 (SIMPLE MAX CUT; M. R. Garey and D. S. Johnson, *Computers and
Intractability*, W. H. Freeman (1979), problem [ND16], comment). -/
public theorem maxDirectedCut_npComplete : Cslib.Complexity.NPComplete maxDirectedCutDec :=
  Cslib.Complexity.NPComplete.mk maxDirectedCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maxDirectedCut)

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
