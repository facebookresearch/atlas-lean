/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphHardness
import CSLibExt.Complexity.NPComplete.ComparabilitySubgraphMemNP

/-!
# COMPARABILITY SUBGRAPH is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph

/-- **COMPARABILITY SUBGRAPH is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT29] TRANSITIVE SUBGRAPH, comment. M.
Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of the 10th Annual ACM
Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355 (Theorem 14). M.
Yannakakis, "Edge-deletion problems", SIAM Journal on Computing 10 (1981), 297-309,
doi:10.1137/0210021. -/
public theorem comparabilitySubgraph_npComplete :
    Cslib.Complexity.NPComplete comparabilitySubgraphDec :=
  Cslib.Complexity.NPComplete.mk comparabilitySubgraph_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_comparabilitySubgraph)

end MetaMathlibExt.Complexity.NPComplete.ComparabilitySubgraph
