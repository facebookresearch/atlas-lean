/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ROOTED DIRECTED PATH GRAPH COMPLETION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT36] PATH GRAPH COMPLETION, p. 199
(comment: "Corresponding problem in which G' must be the intersection graph of a family of
directed paths on an oriented tree (i.e., rooted, with all arcs directed away from the root) is
also NP-complete"; reference: F. Gavril, 1977b).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionDefs
public import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

/-!
# ROOTED DIRECTED PATH GRAPH COMPLETION is NP-complete

INSTANCE: a graph `G = (V, E)` and a non-negative integer `K`.
QUESTION: is there a superset `E'` containing `E` such that `|E' - E| ≤ K` and the graph
`G' = (V, E')` is the intersection graph of a family of directed paths on an oriented tree,
i.e. a rooted tree with all arcs directed away from the root?

This is the variant of PATH GRAPH COMPLETION ([GT36]) in Garey and Johnson's comment, where the
completed graph must be a rooted directed path graph. A rooted directed path graph
(`IsRootedDirectedPathGraph`) has a finite tree `T` (Mathlib's `SimpleGraph.IsTree`) on `Fin m`
with a root `r`, and for every vertex `v` the vertex set `P v` of a path of `T` all of whose
edges point away from the root (each step goes from a tree vertex to one farther from `r`, in
Mathlib's `SimpleGraph.dist`), such that two distinct vertices are adjacent exactly when their
paths share a tree vertex. A path may consist of a single tree vertex. This is
`HamiltonianCircuitDirectedPathGraphsWanted.IsDirectedPathGraph` with the orientation of the
tree fixed by a root, as Garey and Johnson require, instead of arbitrary.

As in `IntervalGraphCompletionWanted`, the supergraph `G'` is a `SimpleGraph` `H` on the same
vertices with `G ≤ H`, and `|E' - E|` is the number of edges of `H` that are not edges of `G`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module imports the proof of membership in `Cslib.Complexity.NP` and states the remaining
polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to ROOTED DIRECTED PATH GRAPH COMPLETION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT36], comment (Gavril, 1977b).
-/
public theorem_wanted satDec_polyManyOneRed_rootedDirectedPathGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rootedDirectedPathGraphCompletionDec

end MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion
