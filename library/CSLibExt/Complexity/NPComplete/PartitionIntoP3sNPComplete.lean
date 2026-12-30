/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PartitionIntoP3sDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoP3sHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoP3sMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO PATHS OF LENGTH 2 is NP-complete

This module proves `partitionIntoP3s_npComplete`: PARTITION INTO PATHS OF LENGTH 2 is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

/-- **PARTITION INTO PATHS OF LENGTH 2 is NP-complete.** The decision problem PARTITION INTO PATHS
OF LENGTH 2 belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one
reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/`
`colorings-and-partitions-into-cliques-and-subgraphs/partition-into-paths-of-length-2/`
`partition-into-p3s-np-complete.md`,
which credits [Michael R. Garey and David S. Johnson, *Computers and Intractability* (PARTITION
INTO PATHS)][garey1979computers] (not read; unverified).

The page also credits, with no full reference (no DOI or public link), Martin E. Dyer and Alan M.
Frieze, *On the complexity of partitioning graphs into connected subgraphs*, Discrete Applied
Mathematics 10 (1985), 139–153 (not read; unverified). -/
public theorem partitionIntoP3s_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete partitionIntoP3sDec :=
  ⟨partitionIntoP3s_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoP3s⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s
