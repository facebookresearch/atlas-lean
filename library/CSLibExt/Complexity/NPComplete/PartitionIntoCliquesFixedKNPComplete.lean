/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness of partitioning a graph into at most `k` cliques
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK

/-- **NP-completeness of partitioning a graph into at most `k` cliques.** For every natural number
`k ≥ 3`, this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a simple graph on the vertices
`0, …, n - 1` with `n ≥ k`, given by `n` and an edge list without loops or repeated edges, together
with the bound `k`, and the question is whether the vertices can be partitioned into at most `k`
cliques; bitstrings that encode no such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, comment: remains
NP-complete for all fixed `K ≥ 3`; solvable in polynomial time for `K ≤ 2`; R. M. Karp,
"Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press
(1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (CLIQUE COVER, by transformation from GRAPH
K-COLORABILITY); M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph
problems", Theoretical Computer Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1 (GRAPH
3-COLORABILITY). -/
public theorem partitionIntoCliquesFixedK_npComplete (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete (partitionIntoCliquesFixedKDec k) :=
  Cslib.Complexity.NPComplete.mk (partitionIntoCliquesFixedK_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_partitionIntoCliquesFixedK k hk))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK
