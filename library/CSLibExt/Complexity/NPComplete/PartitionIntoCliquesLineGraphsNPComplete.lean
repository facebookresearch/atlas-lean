/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO CLIQUES ON LINE GRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES (comment
  [Arjomandi, 1977]); D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth
  edition), Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1
  (row "Edge (or Line)", partition into cliques); A. Munaro, "Bounded clique cover of some
  sparse graphs", Discrete Mathematics 340 (2017), 2208-2216, doi:10.1016/j.disc.2017.04.004
  (NP-complete already for line graphs of triangle-free graphs, a subclass).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs

/-- **PARTITION INTO CLIQUES ON LINE GRAPHS is NP-complete.** The input includes a positive
bound on the number of cliques, at most the number of vertices. The decision problem belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem partitionIntoCliquesLineGraphs_npComplete :
    Cslib.Complexity.NPComplete partitionIntoCliquesLineGraphsDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoCliquesLineGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoCliquesLineGraphs)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs
