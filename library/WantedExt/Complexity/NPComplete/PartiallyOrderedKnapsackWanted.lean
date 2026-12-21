/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTIALLY ORDERED KNAPSACK is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP12] PARTIALLY
ORDERED KNAPSACK;
D. S. Johnson and K. A. Niemi, "On knapsacks, partitions, and a new dynamic
programming technique for trees", Mathematics of Operations Research 8 (1983),
1-14, doi:10.1287/moor.8.1.1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs
public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

/-!
# PARTIALLY ORDERED KNAPSACK is NP-complete

INSTANCE: a finite set `U`, a partial order `<` on `U`, for each `u ∈ U` a size `s(u) ∈ ℤ⁺` and a
value `v(u) ∈ ℤ⁺`, and positive integers `B` and `K`. QUESTION: is there a subset `U' ⊆ U` such
that if `u ∈ U'` and `u' < u`, then `u' ∈ U'`, and such that `∑_{u ∈ U'} s(u) ≤ B` and
`∑_{u ∈ U'} v(u) ≥ K`?

The elements are `Fin n`, `n` the length of the list of (size, value) pairs. The order is given
as the list of its pairs `(a, b)`, meaning `uₐ < u_b`; `WellFormed` requires the relation it
lists to be a strict partial order, Mathlib's `IsStrictOrder` (irreflexive and transitive).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `partiallyOrderedKnapsack_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackMemNP`.
-/

/-- **SAT reduces to PARTIALLY ORDERED KNAPSACK.** The reduction is polynomial-time and preserves
the decision on every bit string.

Underlying hardness: Johnson and Niemi (1983), as stated in Kolliopoulos and Steiner,
*Partially-ordered knapsack and applications to scheduling*, §1, the paragraph stating that
partially ordered knapsack is strongly NP-complete even when the partial order is bipartite. -/
public theorem_wanted satDec_polyManyOneRed_partiallyOrderedKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partiallyOrderedKnapsackDec

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
