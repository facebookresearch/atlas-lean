/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceMemNP
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# RESILIENCE OF THE TRIANGLE QUERY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

/-- **RESILIENCE OF THE TRIANGLE QUERY is NP-complete.** This decision problem over bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. An
instance is a database `D` with binary relations `R`, `S` and `T`, each a finite set of pairs of
natural numbers, and a natural number `k`, and the question is whether `D` satisfies the triangle
query `q△ :- R(x, y), S(y, z), T(z, x)` and there is a set `Γ` of at most `k` tuples of `D` such
that `D - Γ` does not satisfy it; bitstrings that encode no such instance are rejected.

Source: C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, "The complexity of resilience and
responsibility for self-join-free conjunctive queries", Proceedings of the VLDB Endowment 9(3)
(2015), 180-191, doi:10.14778/2850583.2850592, Definition 2 (resilience) and Proposition 10
(`RES(q△)` is NP-complete); extended version arXiv:1507.00674, Definition 2.1 and Proposition 3.3
(reduction from 3SAT). -/
public theorem triangleQueryResilience_npComplete :
    Cslib.Complexity.NPComplete triangleQueryResilienceDec :=
  Cslib.Complexity.NPComplete.mk triangleQueryResilience_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_triangleQueryResilience)

end MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
