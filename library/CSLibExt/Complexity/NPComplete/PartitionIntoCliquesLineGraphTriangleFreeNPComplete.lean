/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreePartitionIntoCliquesLineGraphTriangleFreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO CLIQUES ON LINE GRAPHS OF TRIANGLE-FREE GRAPHS is NP-complete

## Sources

- A. Munaro, "Bounded clique cover of some sparse graphs", Discrete Mathematics 340(9) (2017),
  2208-2216, doi:10.1016/j.disc.2017.04.004.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES and problem
  [GT1] VERTEX COVER.
- ISGCI (gc_708), problem "Clique cover" on line graphs of triangle-free graphs: NP-complete,
  with the attribution to Munaro (2017).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree

/-- **PARTITION INTO CLIQUES ON LINE GRAPHS OF TRIANGLE-FREE GRAPHS is NP-complete.** The input
includes a positive bound on the number of cliques, at most the number of vertices. The decision
problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it. -/
public theorem partitionIntoCliquesLineGraphTriangleFree_npComplete :
    Cslib.Complexity.NPComplete partitionIntoCliquesLineGraphTriangleFreeDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoCliquesLineGraphTriangleFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoCliquesLineGraphTriangleFree)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
