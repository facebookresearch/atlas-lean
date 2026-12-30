/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS is NP-complete

## Sources

- D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching problem",
  Proceedings of the 10th Annual ACM Symposium on Theory of Computing (1978), 240-245,
  doi:10.1145/800133.804353.
- D. G. Kirkpatrick and P. Hell, "On the complexity of general graph factor problems", SIAM
  Journal on Computing 12 (1983), 601-609, doi:10.1137/0212040.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), p. 193, the comment to problem [GT12] PARTITION INTO
  ISOMORPHIC SUBGRAPHS. This is the problem on this page (the $H$-factor problem); Garey and
  Johnson's main [GT12] entry asks instead that the subgraph induced by each $V_i$ be isomorphic
  to $H$, which is PARTITION INTO INDUCED ISOMORPHIC SUBGRAPHS.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS is NP-complete.** For input graphs `G` and `H` with
`|V(G)| = q |V(H)|` for some positive `q`, each part must contain a spanning copy of `H`, not
necessarily induced. The decision problem belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. -/
public theorem partitionIntoIsomorphicSubgraphs_npComplete :
    Cslib.Complexity.NPComplete partitionIntoIsomorphicSubgraphsDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoIsomorphicSubgraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoIsomorphicSubgraphs)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
