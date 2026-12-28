/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BALANCED BICLIQUE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BALANCED COMPLETE
BIPARTITE SUBGRAPH; D. S. Johnson, "The NP-completeness column" (1987).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BalancedBicliqueDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

/-!
# BALANCED BICLIQUE is NP-complete

An undirected graph and a bound `K`. The question is whether the graph contains a complete
bipartite subgraph `K_{K,K}`: two disjoint sets of `K` vertices each, with every cross pair
adjacent. No inducedness is required.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the hardness half of NP-completeness: a polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to BALANCED BICLIQUE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BALANCED COMPLETE BIPARTITE SUBGRAPH; D. S. Johnson, "The NP- completeness
column" (1987). -/
public theorem_wanted satDec_polyManyOneRed_balancedBiclique :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec balancedBicliqueDec

end MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
