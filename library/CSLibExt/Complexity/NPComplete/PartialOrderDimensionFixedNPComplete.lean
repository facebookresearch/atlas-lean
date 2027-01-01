/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedHardness
import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTIAL ORDER DIMENSION FOR FIXED K is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

/-- **PARTIAL ORDER DIMENSION FOR FIXED `K` is NP-complete.** For every natural number `K ≥ 3`, this
decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is the adjacency matrix of an acyclic
transitive digraph on `n` vertices with `K ≤ n²`, that is, of a strict partial order on `n`
elements, and the question is whether the order has dimension at most `K`, that is, whether it is
the intersection of at most `K` linear orders; bitstrings that encode no such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL ORDER DIMENSION (the
fixed-`K ≥ 3` case is listed as open); M. Yannakakis, "The complexity of the partial order dimension
problem", SIAM Journal on Algebraic and Discrete Methods 3 (1982), 351-358, doi:10.1137/0603036. -/
public theorem partialOrderDimensionFixed_npComplete (K : ℕ) (hK : 3 ≤ K) :
    Cslib.Complexity.NPComplete (partialOrderDimensionFixedDec K) :=
  Cslib.Complexity.NPComplete.mk (partialOrderDimensionFixed_mem_NP K hK)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_partialOrderDimensionFixed K hK))

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed
