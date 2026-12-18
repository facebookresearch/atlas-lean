/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BICLUSTER EDITING is NP-complete

Source:
N. Amit, "The bicluster graph editing problem", M.Sc. thesis, Tel Aviv University (2004),
supervised by R. Shamir (Section 1.4: the definitions of bicluster graphs, bicluster editing
sets and BICLUSTER GRAPH EDITING; Chapter 2, Theorem: "Bicluster Graph Editing is NP-complete",
by a reduction from exact cover by 3-sets).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BiclusterEditingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BiclusterEditing

/-!
# BICLUSTER EDITING is NP-complete

INSTANCE: a bipartite graph `G = (U, V, E)` and a nonnegative integer `K`.
QUESTION: is there a set `F ⊆ U × V` with `|F| ≤ K` such that `(U, V, E Δ F)` is a bicluster
graph, that is, every connected component of it is a biclique?

Amit (Section 1.4): "A bipartite graph `G = (U, V, E)` is called a bicluster graph if every
connected component of `G` is a biclique (a complete bipartite subgraph). Define
`E Δ F = (E \ F) ∪ (F \ E)`. If `G` is any bipartite graph and `F ⊂ U × V` is such that
`G' = (U, V, E Δ F)` is a bicluster graph, then `F` is called a bicluster editing set for `G`.
Bicluster Graph Editing: Given a bipartite graph `G` and an integer `k`, determine if `G` has a
bicluster editing set of size at most `k`." Single vertices are allowed as components ("a
singleton bicluster corresponds to a row or a column that does not intersect with any
submatrix"). Edits are pairs of `U × V` only, so the edited graph keeps the sides `U` and `V`.

The sides are `U = Fin p` and `V = Fin q`; the edge list holds pairs `(u, v)` with `u < p`,
`v < q`. Edge sets are `Finset (Fin p × Fin q)`, `E Δ F` is Mathlib's `symmDiff`, and
`bipartiteGraph F` is the graph on `Fin p ⊕ Fin q` with an edge between `u ∈ U` and `v ∈ V`
exactly when `(u, v) ∈ F`. As the sides of the edited graph are fixed, a connected component `C`
is a biclique exactly when every `u ∈ C ∩ U` is adjacent to every `v ∈ C ∩ V`: two vertices
`u ∈ U`, `v ∈ V` joined by a path (Mathlib's `Reachable`) are adjacent (`IsBiclusterGraph`).
Membership in NP: deleting all edges is a bicluster editing set of size `|E|`, so the answer is
yes when `K ≥ |E|`, and otherwise `F` has fewer than `|E|` pairs and is a certificate of size
polynomial in the input, although `p` and `q` are written in binary.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BICLUSTER EDITING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted biclusterEditing_mem_NP :
    biclusterEditingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BICLUSTER EDITING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Amit (2004), Chapter 2. -/
public theorem_wanted satDec_polyManyOneRed_biclusterEditing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec biclusterEditingDec

end MetaMathlibExt.Complexity.NPComplete.BiclusterEditing
