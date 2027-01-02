/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKHardness
import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with fixed `K ≥ 5` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

/-- **MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with fixed `K ≥ 5` is NP-complete.** For every
natural number `K ≥ 5`, this decision problem over bitstrings, with the length bound fixed to `K`,
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. An
instance is a simple graph on the vertices `0, …, n - 1` with `n ≥ K`, given by `n` and an edge list
without loops or repeated edges, two distinct vertices `s` and `t`, and an integer `J` with
`1 ≤ J ≤ n`, and the question is whether there are `J` pairwise edge-disjoint paths from `s` to `t`,
each with at most `K` edges; bitstrings that encode no such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 217, problem [ND41] MAXIMUM LENGTH-BOUNDED DISJOINT
PATHS, comment; A. Itai, Y. Perl, and Y. Shiloach, "The complexity of finding maximum disjoint paths
with length constraints", Networks 12 (1982), 277-286, doi:10.1002/net.3230120306. -/
public theorem maximumLengthBoundedEdgeDisjointPathsFixedK_npComplete (K : ℕ) (hK : 5 ≤ K) :
    Cslib.Complexity.NPComplete (fixedBoundDec K) :=
  Cslib.Complexity.NPComplete.mk (maximumLengthBoundedEdgeDisjointPathsFixedK_mem_NP K hK)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_maximumLengthBoundedEdgeDisjointPathsFixedK K hK))

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
