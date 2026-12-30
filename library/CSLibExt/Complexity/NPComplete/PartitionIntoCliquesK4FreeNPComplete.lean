/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO CLIQUES ON K_4-FREE GRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, comment:
  remains NP-complete for graphs containing no complete subgraphs on 4 vertices (see the
  construction for PARTITION INTO TRIANGLES in Chapter 3, Theorem 3.7).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer
  Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (the unrestricted
  problem, there called CLIQUE COVER).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free

/-- **PARTITION INTO CLIQUES ON K_4-FREE GRAPHS is NP-complete.** The input includes a positive
bound on the number of cliques, at most the number of vertices. The decision problem belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem partitionIntoCliquesK4Free_npComplete :
    Cslib.Complexity.NPComplete partitionIntoCliquesK4FreeDec :=
  Cslib.Complexity.NPComplete.mk partitionIntoCliquesK4Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionIntoCliquesK4Free)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
