/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STEINER TREE IN CHORDAL BIPARTITE GRAPHS is NP-complete

Source:
H. Müller and A. Brandstädt, "The NP-completeness of Steiner tree and dominating set for chordal
bipartite graphs", Theoretical Computer Science 53 (1987), 257-265,
doi:10.1016/0304-3975(87)90067-3.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.SteinerTreeWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteSatDecPolyManyOneRedSteinerTreeChordalBipartite

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-!
# STEINER TREE IN CHORDAL BIPARTITE GRAPHS is NP-complete

INSTANCE: a chordal bipartite graph `G = (V, E)` (bipartite, and every cycle of length at least
`6` has a chord), a terminal set `R ⊆ V`, and a positive integer `K`. QUESTION: is there a
subtree of `G` containing every vertex of `R` with at most `K` vertices?

This is STEINER TREE IN GRAPHS (Garey and Johnson [ND12], `SteinerTreeWanted`) with unit edge
weights, restricted to chordal bipartite graphs, whose NP-completeness Müller and Brandstädt
prove (title result; the full text was not available). A graph is chordal bipartite when it is
bipartite and each cycle of length at least `6` has a chord, an edge joining two vertices of the
cycle that is not an edge of the cycle: `IsChordalBipartite G`, with Mathlib's
`SimpleGraph.IsBipartite`, `SimpleGraph.Walk.IsCycle` and `SimpleGraph.Walk.IsChord` (exactly
that notion of chord).

The instance type and the question are those of `WantedExt.Complexity.NPComplete.SteinerTreeWanted`
(`SteinerTree.SteinerTreeInstance`: a vertex count, weighted edges `(u, v, w)`, the terminals `R`
and the bound; `SteinerTree.SteinerTreeFeasible`: some sublist of the edges of total weight at
most the bound connects all terminals). The restriction is added to `WellFormed`: the parent's
well-formedness, every edge weight equal to `1`, the graph of all edges
(`SteinerTree.Graph i i.2.1`) is chordal bipartite, at least one vertex, and `0 < K`. A tree
with at most `K` vertices has at most `K - 1` edges, and a connecting edge set with at most
`K - 1` edges contains a tree with at most `K` vertices containing `R` (a single vertex when `R`
is empty), so with unit weights the question is the parent's question with edge budget `K - 1`
(`toEdgeBudget`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The polynomial-time many-one reduction is proved and re-exported by the module
header above; only NP membership remains wanted here.
-/

/-- **STEINER TREE IN CHORDAL BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted steinerTreeChordalBipartite_mem_NP :
    steinerTreeChordalBipartiteDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite
