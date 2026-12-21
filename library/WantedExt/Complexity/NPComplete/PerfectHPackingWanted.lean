/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PERFECT H-PACKING is NP-complete for every fixed H with a component of at least 3 vertices

Source:
D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching
problem", Proceedings of the 10th Annual ACM Symposium on Theory of Computing
(1978), 240-245, doi:10.1145/800133.804353;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), comment to problem [GT12]
PARTITION INTO ISOMORPHIC SUBGRAPHS.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PerfectHPackingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

/-!
# PERFECT H-PACKING is NP-complete for every fixed H with a component of at least 3 vertices

For a fixed graph `H`: INSTANCE: a graph `G = (V, E)` with `|V|` divisible by `|V(H)|`.
QUESTION: can `V` be partitioned into blocks, each inducing a subgraph of `G` that contains a
spanning copy of `H`? Kirkpatrick and Hell prove this NP-complete whenever `H` has a connected
component with at least 3 vertices (when every component of `H` has at most 2 vertices, the
problem is solvable in polynomial time via matching).

`H` is not part of the instance: it is the pattern `(m, hs)` (vertices `Fin m`, simple edge list
`hs`), a parameter of the decision problem `perfectHPackingDec m hs`, and the theorem is stated
for every pattern satisfying `ValidPattern`. The question and the well-formedness condition are
those of `CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs` (the `H`-factor
form, where each block's induced subgraph has a spanning subgraph isomorphic to `H`), applied to
the instance with that fixed pattern (`withPattern`); its well-formedness asks `|V| = q|V(H)|`
for a positive integer `q`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
The other half of NP-completeness, membership in NP, is proved by `perfectHPacking_mem_NP` in
`CSLibExt.Complexity.NPComplete.PerfectHPackingMemNP`.
-/

/-- **SAT reduces to PERFECT H-PACKING for every fixed `H` with a connected component of at least
3 vertices.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kirkpatrick and Hell (1978); Garey and Johnson (1979),
comment to [GT12]. -/
public theorem_wanted satDec_polyManyOneRed_perfectHPacking (m : ℕ) (hs : List (ℕ × ℕ))
    (hH : ValidPattern m hs) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (perfectHPackingDec m hs)

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
