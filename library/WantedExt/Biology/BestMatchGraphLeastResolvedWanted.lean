/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import WantedExt.Biology.CorrectedTwoColourCharacterizationWanted

/-!
# Connectedness and least resolved trees of best match graphs

Rooted phylogenetic trees are represented by their cluster systems, as in
`Domains.Biology.Phylogenetics.AhoTreeCharacterization`: the tree below a vertex is its
cluster, the root is the whole leaf set, the children of a vertex are given by
`Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories.children`, contracting
the edge above an inner vertex deletes its cluster, and the best match graph of a leaf-coloured
tree is `WantedExt.Biology.AhoTreeCharacterizationWanted.bestMatchGraph`.

## Main statements

* `bestMatchGraph_connected_iff`: a best match graph is connected exactly when some child of
  the root misses a colour, and otherwise each connected component lies below one child of
  the root.
* `isRedundant_iff_forall_not_isClassRoot`: for a connected two-coloured best match graph,
  an edge of an explaining tree is redundant exactly when it is an inner edge whose lower end
  is the root of no thinness class.
* `isRedundant_erase_iff` and `explains_sdiff_iff`: redundant edges can be contracted in any
  order.
* `leastResolved_contractRedundant`: contracting all redundant edges of any explaining tree
  of a connected two-coloured best match graph gives its unique least resolved tree.
* `triplesConsistent_informativeTriples_and_not_isBestMatchGraph`: consistency of the
  informative triples does not make a two-coloured digraph a best match graph.

## References

* M. Geiß, E. Chávez, M. González Laffitte, A. López Sánchez, B. M. R. Stadler,
  D. I. Valdivia, M. Hellmuth, M. Hernández Rosales, P. F. Stadler, "Best match graphs",
  Journal of Mathematical Biology 78 (2019), 2015–2057,
  https://doi.org/10.1007/s00285-019-01332-9.
-/

@[expose] public section

namespace WantedExt.Biology.BestMatchGraphLeastResolvedWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted
open WantedExt.Biology.CorrectedTwoColourCharacterizationWanted
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children)

/-- Two vertices of a digraph are in the thinness relation when they have the same
out-neighbours and the same in-neighbours.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Definition 3, https://doi.org/10.1007/s00285-019-01332-9. -/
def ThinEquiv {α : Type*} (G : Digraph α) (x y : α) : Prop :=
  (∀ z, G.Adj x z ↔ G.Adj y z) ∧ ∀ z, G.Adj z x ↔ G.Adj z y

/-- In the tree with cluster system `H`, the cluster `C` is the root of the thinness class of
`x` in the digraph `G`: `C` is the largest last-common-ancestor cluster `lcaCluster H a b` of a
vertex `a` thinness-related to `x` and an out-neighbour `b` of `a`, that is, it is one of these
clusters and contains all of them.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Definition 4, https://doi.org/10.1007/s00285-019-01332-9. -/
def IsClassRoot {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (Finset α))
    (G : Digraph α) (x : α) (C : Finset α) : Prop :=
  (∃ a b : α, ThinEquiv G x a ∧ G.Adj a b ∧ lcaCluster H a b = C) ∧
    ∀ a b : α, ThinEquiv G x a → G.Adj a b → lcaCluster H a b ⊆ C

/-- The edge above the cluster `C` of the tree with cluster system `H` is redundant for the
vertex-coloured digraph `G` with colouring `σ`: it is an inner edge (`C` is neither a single
leaf nor the whole leaf set), and contracting it, which deletes `C` from `H`, gives a tree
that explains `G`.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Section 3.2 (edge contraction) and Definition 5,
https://doi.org/10.1007/s00285-019-01332-9. -/
def IsRedundant {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) (C : Finset α) : Prop :=
  C ∈ H ∧ 1 < C.card ∧ C ≠ Finset.univ ∧ Explains (H.erase C) G σ

/-- The tree obtained from the tree with cluster system `H` by contracting all its edges that
are redundant for the vertex-coloured digraph `G` with colouring `σ`: the clusters of `H`
whose edge is not redundant.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Section 3.2 (contraction of an edge set) and Theorem 2,
https://doi.org/10.1007/s00285-019-01332-9. -/
noncomputable def contractRedundant {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Finset (Finset α) := by
  classical
  exact H.filter fun C => ¬ IsRedundant H G σ C

/-- The four-vertex digraph of the source's example on informative triples: with vertices
`0 = a`, `1 = b`, `2 = b'` and `3 = a'`, its arcs are `a → b`, `b → a` and `b' → a`, and `a'`
has no arcs.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Section 3.4, Fig. 9, https://doi.org/10.1007/s00285-019-01332-9. -/
def isolatedSinkGraph : Digraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0)

/-- The two-colouring of the source's example on informative triples: vertices `0 = a` and
`3 = a'` have colour `0`, and vertices `1 = b` and `2 = b'` have colour `1`.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Section 3.4, Fig. 9, https://doi.org/10.1007/s00285-019-01332-9. -/
def isolatedSinkColour (x : Fin 4) : Fin 2 := if x = 1 ∨ x = 2 then 1 else 0

/-- **Connectedness of best match graphs.** Let `H` be the cluster system of a rooted
phylogenetic tree on a finite leaf set, coloured by a surjective map `σ` onto `n ≥ 2`
colours. The best match graph of `(H, σ)`, with arc orientations forgotten, is connected if
and only if the root has a child whose cluster misses some colour. Moreover, if it is not
connected, then each of its connected components lies inside the cluster of a single child of
the root.

The hypothesis `2 ≤ n` is the source's standing assumption of at least two colours.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Theorem 1, https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted bestMatchGraph_connected_iff
    (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) (hn : 2 ≤ n)
    (H : Finset (Finset α)) (hH : IsHierarchy Finset.univ H)
    (σ : α → Fin n) (hσ : Function.Surjective σ) :
    ((SimpleGraph.fromRel (bestMatchGraph H σ).Adj).Connected ↔
      ∃ C ∈ children H Finset.univ, ∃ s : Fin n, ∀ x ∈ C, σ x ≠ s) ∧
    (¬ (SimpleGraph.fromRel (bestMatchGraph H σ).Adj).Connected →
      ∀ x : α, ∃ C ∈ children H Finset.univ,
        ∀ y : α, (SimpleGraph.fromRel (bestMatchGraph H σ).Adj).Reachable x y → y ∈ C)

/-- **Redundant edges of a two-coloured best match graph.** Let `G` be a digraph on a finite
vertex set, coloured by `σ` with two colours, that is connected once arc orientations are
forgotten, and let the rooted phylogenetic tree with cluster system `H` explain `(G, σ)`.
For a cluster `C` of `H` other than the whole leaf set, the edge above `C` is redundant (it
is an inner edge, and contracting it leaves a tree that explains `(G, σ)`) if and only if it is
an inner edge (`C` has more than one leaf) and `C` is the root of no thinness class of `G`.
Here the thinness classes group vertices with the same out- and in-neighbours, and the root of
a class is the largest last-common-ancestor cluster of a vertex of the class and one of its
out-neighbours.

The surjectivity hypothesis `_hσ`, the source's setting of exactly two colours, is kept
although the statement does not need it: a best match graph with one colour has no arcs, so
a connected one has a single vertex.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Lemma 5 and Theorem 2, https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted isRedundant_iff_forall_not_isClassRoot
    (α : Type*) [Fintype α] [DecidableEq α] (G : Digraph α) (σ : α → Fin 2)
    (_hσ : Function.Surjective σ) (hconnected : (SimpleGraph.fromRel G.Adj).Connected)
    (H : Finset (Finset α)) (hH : Explains H G σ) (C : Finset α) (hC : C ∈ H)
    (hroot : C ≠ Finset.univ) :
    IsRedundant H G σ C ↔ 1 < C.card ∧ ∀ x : α, ¬ IsClassRoot H G x C

/-- **Contracting one redundant edge keeps the others redundant.** Let `G` be a digraph on a
finite vertex set, coloured by `σ` with two colours, that is connected once arc orientations
are forgotten, and let the rooted phylogenetic tree with cluster system `H` explain `(G, σ)`.
If the edge above the cluster `C` is redundant, then for every other cluster `D` the edge
above `D` is redundant in the tree obtained by contracting the edge above `C` if and only if
it is redundant in `H`; and if both edges are redundant in `H`, then contracting both gives a
tree that explains `(G, σ)`.

The surjectivity hypothesis `_hσ` and the connectedness hypothesis `_hconnected`, the source's
setting, are kept although the statement needs neither. It follows from `explains_sdiff_iff`,
which, like the source's Corollary 2, assumes no connectedness; and with one colour a best match
graph has no arcs, so that every inner edge is redundant.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Lemma 6, https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted isRedundant_erase_iff
    (α : Type*) [Fintype α] [DecidableEq α] (G : Digraph α) (σ : α → Fin 2)
    (_hσ : Function.Surjective σ) (_hconnected : (SimpleGraph.fromRel G.Adj).Connected)
    (H : Finset (Finset α)) (hH : Explains H G σ) (C D : Finset α)
    (hC : IsRedundant H G σ C) (hDC : D ≠ C) :
    (IsRedundant (H.erase C) G σ D ↔ IsRedundant H G σ D) ∧
      (IsRedundant H G σ D → Explains ((H.erase C).erase D) G σ)

/-- **Redundant edges can be contracted in any order.** Let `G` be a digraph on a finite
vertex set, coloured by `σ` with two colours, and let the rooted phylogenetic tree with
cluster system `H` explain `(G, σ)`. If every edge above a cluster of the set `A` is
redundant, then contracting all of them (deleting `A` from `H`) gives a tree that explains
`(G, σ)`. Moreover, for every set `B` of clusters of that contracted tree, contracting the
edges above `B` as well gives a tree that explains `(G, σ)` if and only if every edge above a
cluster of `B` is redundant in `H`.

The surjectivity hypothesis `_hσ`, the source's setting of exactly two colours, is kept
although the statement does not need it: a best match graph with one colour has no arcs, and
then every inner edge is redundant.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Corollary 2, https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted explains_sdiff_iff
    (α : Type*) [Fintype α] [DecidableEq α] (G : Digraph α) (σ : α → Fin 2)
    (_hσ : Function.Surjective σ) (H : Finset (Finset α)) (hH : Explains H G σ)
    (A : Finset (Finset α)) (hA : ∀ C ∈ A, IsRedundant H G σ C) :
    Explains (H \ A) G σ ∧
      ∀ B : Finset (Finset α), B ⊆ H \ A →
        (Explains ((H \ A) \ B) G σ ↔ ∀ C ∈ B, IsRedundant H G σ C)

/-- **The unique least resolved tree of a connected two-coloured best match graph.** Let `G`
be a digraph on a finite vertex set, coloured by `σ` with two colours, that is connected once
arc orientations are forgotten, and let the rooted phylogenetic tree with cluster system `H`
explain `(G, σ)`. Contracting all redundant edges of `H` gives a tree `T'` that explains
`(G, σ)` and is least resolved: contracting any nonempty set of its inner edges gives a tree
that no longer explains `(G, σ)`. Moreover, `T'` is the only tree explaining `(G, σ)` in which
contracting any single inner edge changes the best match graph. Finally, the clusters of `T'`
are clusters of `H`, that is, `H` displays `T'`.

The surjectivity hypothesis `_hσ` and the connectedness hypothesis `_hconnected`, the source's
setting, are kept although the statement needs neither. It follows from `explains_sdiff_iff`,
which, like the source's Corollary 2, assumes no connectedness, and from the uniqueness of least
resolved trees in
`WantedExt.Biology.AhoTreeCharacterizationWanted.isBestMatchGraph_iff_ahoTree_explains`; and
with one colour a best match graph has no arcs, so that every inner edge is redundant.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Definition 6 and Theorem 2, https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted leastResolved_contractRedundant
    (α : Type*) [Fintype α] [DecidableEq α] (G : Digraph α) (σ : α → Fin 2)
    (_hσ : Function.Surjective σ) (_hconnected : (SimpleGraph.fromRel G.Adj).Connected)
    (H : Finset (Finset α)) (hH : Explains H G σ) :
    Explains (contractRedundant H G σ) G σ ∧
      (∀ A ⊆ contractRedundant H G σ, A.Nonempty →
        (∀ C ∈ A, 1 < C.card ∧ C ≠ Finset.univ) →
          ¬ Explains (contractRedundant H G σ \ A) G σ) ∧
      (∀ H' : Finset (Finset α), LeastResolved H' G σ → H' = contractRedundant H G σ) ∧
      contractRedundant H G σ ⊆ H

/-- **Consistent informative triples do not make a best match graph.** The two-coloured
four-vertex digraph with vertices `a`, `b` (arcs `a → b` and `b → a`), `b'` (arc `b' → a`)
and `a'` (no arcs), where `a` and `a'` share one colour and `b` and `b'` the other, has a
consistent set of informative triples (some rooted phylogenetic tree displays all of them),
but no rooted phylogenetic tree explains it.

Source: M. Geiß et al., "Best match graphs", Journal of Mathematical Biology 78 (2019),
2015–2057, Section 3.4, Fig. 9, https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted triplesConsistent_informativeTriples_and_not_isBestMatchGraph :
    TriplesConsistent (informativeTriples isolatedSinkGraph isolatedSinkColour) ∧
      ¬ IsBestMatchGraph isolatedSinkGraph isolatedSinkColour

end WantedExt.Biology.BestMatchGraphLeastResolvedWanted
