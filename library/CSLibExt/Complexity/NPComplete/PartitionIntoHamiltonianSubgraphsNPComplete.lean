/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT13] PARTITION INTO HAMILTONIAN SUBGRAPHS
  (credited there to L. G. Valiant, unpublished).
- B. Manthey, "On approximating restricted cycle covers", SIAM Journal on Computing 38 (2008),
  181-206, doi:10.1137/060676003 (Section 1: deciding whether a directed graph has a cycle cover
  all of whose cycles have length at least three is NP-complete, citing Garey and Johnson).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

/-- **PARTITION INTO HAMILTONIAN SUBGRAPHS is NP-complete.** The graph is directed, and each
part has at least three vertices. The decision problem belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it. -/
public theorem partitionIntoHamiltonianSubgraphs_npComplete :
    Cslib.Complexity.NPComplete partitionIntoHamiltonianSubgraphsDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoHamiltonianSubgraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphs)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs
