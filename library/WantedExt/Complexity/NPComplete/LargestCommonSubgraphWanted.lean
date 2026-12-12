/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LARGEST COMMON SUBGRAPH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT49] LARGEST
COMMON SUBGRAPH (transformation from CLIQUE; no other reference given there).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LargestCommonSubgraphDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph

/-!
# LARGEST COMMON SUBGRAPH is NP-complete

INSTANCE: graphs `G = (V₁, E₁)`, `H = (V₂, E₂)`, and a positive integer `K`.
QUESTION: do there exist subsets `E₁' ⊆ E₁` and `E₂' ⊆ E₂` with `|E₁'| = |E₂'| ≥ K` such that
the two subgraphs `G' = (V₁, E₁')` and `H' = (V₂, E₂')` are isomorphic?

A subset `E₁' ⊆ E₁` is the same thing as a spanning subgraph `G' ≤ G` on `V₁` (Mathlib's
order on `SimpleGraph`), with edge set `E₁'`; likewise for `H`. Isomorphism is Mathlib's
`SimpleGraph.Iso`. As in the source, the subgraphs keep all vertices, so a yes-instance has
`|V₁| = |V₂|`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from CLIQUE (`Cslib.Complexity.Karp.cliqueDec`).
-/

/-- **LARGEST COMMON SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted largestCommonSubgraph_mem_NP :
    largestCommonSubgraphDec ∈ Cslib.Complexity.NP

/-- **CLIQUE reduces to LARGEST COMMON SUBGRAPH.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT49]. -/
public theorem_wanted cliqueDec_polyManyOneRed_largestCommonSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec largestCommonSubgraphDec

end MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph
