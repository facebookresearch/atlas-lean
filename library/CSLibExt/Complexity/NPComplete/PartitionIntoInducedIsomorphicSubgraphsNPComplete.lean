/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO INDUCED ISOMORPHIC SUBGRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), p. 193, problem [GT12] PARTITION INTO ISOMORPHIC
  SUBGRAPHS (main entry), credited there to [Kirkpatrick and Hell, 1978], transformation from
  3DM.
- D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching problem",
  Proceedings of the 10th Annual ACM Symposium on Theory of Computing (1978), 240-245,
  doi:10.1145/800133.804353.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs

/-- **PARTITION INTO INDUCED ISOMORPHIC SUBGRAPHS is NP-complete.** For input graphs `G` and `H`
with `|V(G)| = q |V(H)|` for some positive `q`, the parts must induce copies of `H`. The
decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it. -/
public theorem partitionIntoInducedIsomorphicSubgraphs_npComplete :
    Cslib.Complexity.NPComplete partitionIntoInducedIsomorphicSubgraphsDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoInducedIsomorphicSubgraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoInducedIsomorphicSubgraphs)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
