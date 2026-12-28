/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# DOMINATING SET on split graphs is NP-complete

`MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.dominatingSetSplitGraphs_npComplete`
proves that DOMINATING SET on split graphs is NP-complete.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

/-- **DOMINATING SET ON SPLIT GRAPHS is NP-complete.** The decision problem DOMINATING SET ON
SPLIT GRAPHS belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one
reduction to it.

Source: Derived here from the repository page
[DOMINATING SET ON SPLIT GRAPHS is NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/graph-covering-and-domination/domination-identifying-codes-and-metric-dimension/dominating-set-on-restricted-graph-classes/dominating-set-split-graphs-np-complete.md),
which gives no full reference for its second source and credits [A. A. Bertossi, *Dominating
sets for split and bipartite graphs*][bertossi1984dominating] (not read; unverified), and M. R.
Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET (not read; unverified). -/
theorem dominatingSetSplitGraphs_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete dominatingSetSplitGraphsDec :=
  -- Membership in NP, and NP-hardness carried from SAT (Cook–Levin) along the reduction.
  ⟨dominatingSetSplitGraphs_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_dominatingSetSplitGraphs⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs
