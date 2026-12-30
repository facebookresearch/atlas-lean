/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITION INTO CLIQUES ON GRAPHS OF MAXIMUM DEGREE AT MOST k is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree

/-- **PARTITION INTO CLIQUES ON GRAPHS OF MAXIMUM DEGREE AT MOST `k` is NP-complete.** For every
natural number `k ≥ 3`, this decision problem over bitstrings belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it. An instance is a simple graph on the
vertices `0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, in which
every vertex has degree at most `k`, and an integer `K` with `1 ≤ K ≤ n`, and the question is
whether the vertices can be partitioned into at most `K` cliques; bitstrings that encode no such
instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, the problem
restricted here; D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of
Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (degree-k graphs,
PARTITION INTO CLIQUES: NP-complete); M. R. Cerioli, L. Faria, T. O. Ferreira, C. A. J. Martinhon,
F. Protti and B. Reed, "Partition into cliques for cubic graphs: Planar case, complexity and
approximation", Discrete Applied Mathematics 156(12) (2008), 2270-2278,
doi:10.1016/j.dam.2007.10.015; C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva,
"Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021. -/
public theorem partitionIntoCliquesMaxDegree_npComplete (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete (partitionIntoCliquesMaxDegreeDec k) :=
  Cslib.Complexity.NPComplete.mk (partitionIntoCliquesMaxDegree_mem_NP k)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_partitionIntoCliquesMaxDegree k hk))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree
