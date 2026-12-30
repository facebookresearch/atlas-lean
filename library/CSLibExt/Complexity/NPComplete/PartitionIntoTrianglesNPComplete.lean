/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO TRIANGLES is NP-complete

This module proves `partitionIntoTriangles_npComplete`: PARTITION INTO TRIANGLES is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

/-- **PARTITION INTO TRIANGLES is NP-complete.** The decision problem PARTITION INTO TRIANGLES
belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to
it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/`
`colorings-and-partitions-into-cliques-and-subgraphs/`
`partition-into-triangles/partition-into-triangles-np-complete.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability* (PARTITION INTO
TRIANGLES)][garey1979computers] (not read; unverified) and [D. G. Kirkpatrick and P. Hell, *On the
complexity of general graph factor problems*, SIAM Journal on Computing 12
(pp. 601–609)][kirkpatrickHell1983] (not read; unverified). -/
public theorem partitionIntoTriangles_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete partitionIntoTrianglesDec :=
  ⟨partitionIntoTriangles_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoTriangles⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
