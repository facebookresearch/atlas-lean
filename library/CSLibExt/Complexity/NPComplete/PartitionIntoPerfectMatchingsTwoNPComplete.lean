/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO TWO PERFECT MATCHINGS is NP-complete

This module proves `partitionIntoPerfectMatchingsTwo_npComplete`: PARTITION INTO TWO PERFECT
MATCHINGS is NP-complete.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

/-- **PARTITION INTO TWO PERFECT MATCHINGS is NP-complete.** The decision problem PARTITION INTO
TWO PERFECT MATCHINGS belongs to NP, and every decision problem $L$ in NP has a polynomial-time
many-one reduction to it.

Source: Derived here from the repository page
[PARTITION INTO TWO PERFECT MATCHINGS is NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/partition-into-subgraphs/partition-into-perfect-matchings-two-np.md),
which gives no full reference for its first source and credits M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979),
problem [GT16] PARTITION INTO PERFECT MATCHINGS, comment (not read; unverified),
[T. J. Schaefer, *The complexity of satisfiability problems*][schaefer1978complexity]
(not read; unverified), and [E. D. Demaine, K. Karntikoon and N. Pitimanaaree, *2-Colorable
perfect matching is NP-complete in 2-connected 3-regular planar graphs*][demaine2025colorable]
(not read; unverified). -/
theorem partitionIntoPerfectMatchingsTwo_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete partitionIntoPerfectMatchingsTwoDec :=
  ⟨partitionIntoPerfectMatchingsTwo_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoPerfectMatchingsTwo⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
