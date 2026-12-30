/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsSatDecPolyManyOneRedPartitionIntoPerfectMatchings
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO PERFECT MATCHINGS is NP-complete

This module proves `partitionIntoPerfectMatchings_npComplete`: PARTITION INTO PERFECT MATCHINGS is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

/-- **PARTITION INTO PERFECT MATCHINGS is NP-complete.** The decision problem PARTITION INTO
PERFECT MATCHINGS belongs to NP, and every decision problem $L$ in NP has a polynomial-time
many-one reduction to it.

Source: Derived here from the repository page
[PARTITION INTO PERFECT MATCHINGS is NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/partition-into-subgraphs/partition-into-perfect-matchings-np-comp.md),
which gives no full reference for its first source and credits M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979),
problem [GT16] PARTITION INTO PERFECT MATCHINGS (not read; unverified), and
[T. J. Schaefer, *The complexity of satisfiability problems*][schaefer1978complexity]
(not read; unverified). -/
public theorem partitionIntoPerfectMatchings_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete partitionIntoPerfectMatchingsDec :=
  ⟨partitionIntoPerfectMatchings_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoPerfectMatchings⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
