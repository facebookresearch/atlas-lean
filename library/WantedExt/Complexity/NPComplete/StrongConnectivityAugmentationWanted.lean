/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STRONG CONNECTIVITY AUGMENTATION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND19] STRONG CONNECTIVITY
AUGMENTATION;
K. P. Eswaran and R. E. Tarjan, "Augmentation problems", SIAM Journal on Computing 5 (1976),
653-665, doi:10.1137/0205044.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationMemNP
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation

/-!
# STRONG CONNECTIVITY AUGMENTATION is NP-complete

Given a directed graph `G = (V, A)`, a weight `w(u, v) ∈ Z⁺` for each ordered pair
`(u, v) ∈ V × V`, and a positive integer `B`, is there a set `A'` of ordered pairs of
vertices from `V` such that `∑_{a ∈ A'} w(a) ≤ B` and the graph `G' = (V, A ∪ A')` is
strongly connected?

The vertices are `0, ..., n - 1`; as in the repository's other directed-graph problems,
`G` has no loops. The weights are an `n × n` matrix of positive entries. `A'` is a list of
ordered pairs of vertices; listing a pair twice only adds its weight twice. Strong
connectivity: every vertex reaches every vertex along arcs of `G'`
(`Relation.ReflTransGen` of the adjacency of a Mathlib `Digraph`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The membership half of NP-completeness, `strongConnectivityAugmentation_mem_NP`, is proved in
`CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationMemNP`. This module asks for a
polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_strongConnectivityAugmentation`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- **SAT reduces to STRONG CONNECTIVITY AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND19]; Eswaran and Tarjan
(1976). -/
public theorem_wanted satDec_polyManyOneRed_strongConnectivityAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec strongConnectivityAugmentationDec

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation
