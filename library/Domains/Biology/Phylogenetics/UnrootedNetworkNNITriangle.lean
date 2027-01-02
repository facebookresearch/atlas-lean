/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.NetworkMoves
public import Domains.Biology.Phylogenetics.NumberedNetworkSpace
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.Cyclomatic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Finite.Sum

/-!
# Tiers and moves of unrooted binary phylogenetic networks

The states are finite connected simple graphs, up to isomorphism fixing every taxon label.
Internal vertices are not labelled. The cycle rank determines the vertex count at fixed leaf set.
Triangle expansion raises this rank by one, so connectivity by nearest-neighbor interchanges
within every tier suffices for connectivity of the whole space for a fixed leaf set of at least
three taxa.
-/

@[expose] public section

namespace Phylogenetics

/-- An unrooted binary network on `X` is a finite connected simple graph with distinct leaves
labelled by `X`, each labelled vertex of degree one and every unlabelled vertex of degree three.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
structure UnrootedNetwork (X : Type) where
  /-- The vertices, including both the taxa and the unlabelled vertices.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  Vertex : Type
  /-- The vertex carrier is finite.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  [finite : Finite Vertex]
  /-- The underlying simple undirected graph.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  graph : SimpleGraph Vertex
  /-- Every pair of vertices can be joined by a walk.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  connected : graph.Connected
  /-- The embedding assigning a distinct leaf to each taxon.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  leaf : X ↪ Vertex
  /-- A taxon labels a vertex of degree one.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  leaf_degree (x : X) : Nat.card (graph.neighborSet (leaf x)) = 1
  /-- Each vertex without a taxon label has degree three.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2. -/
  internal_degree (v : Vertex) (hv : v ∉ Set.range leaf) : Nat.card (graph.neighborSet v) = 3

attribute [instance] UnrootedNetwork.finite

namespace UnrootedNetwork

/-- The reticulation number of a finite connected unrooted network is its cycle rank,
`|E| + 1 - |V|`.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5 (tier index, expressed as cycle rank). -/
noncomputable def reticulation {X : Type} (N : UnrootedNetwork X) : ℕ :=
  @StatMech.Lattice.cyclomaticNumber _ N.graph (Fintype.ofFinite _) (Fintype.ofFinite _)

/-- A finite connected unrooted binary network has reticulation number zero exactly when its
underlying graph is a tree.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, proof of Theorem 3 and §5 (tier zero). -/
theorem reticulation_eq_zero_iff_isTree {X : Type} (N : UnrootedNetwork X) :
    N.reticulation = 0 ↔ N.graph.IsTree := by
  let := Fintype.ofFinite N.Vertex
  let := Fintype.ofFinite N.graph.edgeSet
  exact (StatMech.Lattice.cyclomaticNumber_eq_zero_iff_isAcyclic N.connected).trans
    ⟨fun h => ⟨N.connected, h⟩, fun h => h.isAcyclic⟩

/-- Every finite connected unrooted binary network on `X` satisfies
`|V| + 2 = 2 (|X| + r)`, where `r = |E| + 1 - |V|` is its reticulation number.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5, `2(|X| - 1 + i)` vertices in tier `i`;
the cycle-rank form follows from the degree sum. -/
theorem card_vertex_add_two {X : Type} (N : UnrootedNetwork X) :
    Nat.card N.Vertex + 2 = 2 * (Nat.card X + N.reticulation) := by
  classical
  let := Fintype.ofFinite N.Vertex
  let : Finite X := Finite.of_injective N.leaf N.leaf.injective
  let := Fintype.ofFinite X
  let L : Finset N.Vertex := Finset.univ.image N.leaf
  have hL : L.card = Fintype.card X := by simp [L, Finset.card_image_of_injective, N.leaf.injective]
  have hd (v : N.Vertex) : N.graph.degree v + (if v ∈ L then 2 else 0) = 3 := by
    by_cases hv : v ∈ L
    · obtain ⟨x, rfl⟩ : v ∈ Set.range N.leaf := by simpa [L] using hv
      have h := N.leaf_degree x
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
      simp [h, hv]
    · have h := N.internal_degree v (by simpa [L] using hv)
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
      simp [h, hv]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset N.Vertex)) rfl (fun v _ => hd v)
  simp only [Finset.sum_add_distrib, N.graph.sum_degrees_eq_twice_card_edges,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    N.graph.edgeFinset_card, hL] at hs
  have hs' : 2 * Fintype.card N.graph.edgeSet + Fintype.card X * 2 =
      Fintype.card N.Vertex * 3 := by exact_mod_cast hs
  have hc := N.connected.card_vert_le_card_edgeSet_add_one
  have hr : N.reticulation = Nat.card N.graph.edgeSet + 1 - Nat.card N.Vertex := by
    let := Fintype.ofFinite N.graph.edgeSet
    simp [reticulation, StatMech.Lattice.cyclomaticNumber, SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card]
  rw [hr]
  simp only [Nat.card_eq_fintype_card] at hc ⊢
  omega

/-- Two unrooted binary networks with the same leaf set have the same vertex count exactly when
 their reticulation numbers agree.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5 (tiers). -/
theorem card_vertex_eq_iff {X : Type} (N M : UnrootedNetwork X) :
    Nat.card N.Vertex = Nat.card M.Vertex ↔ N.reticulation = M.reticulation := by
  have := N.card_vertex_add_two
  have := M.card_vertex_add_two
  omega

private theorem exists_internal {X : Type} (N : UnrootedNetwork X) (hX : 3 ≤ Nat.card X) :
    ∃ v : N.Vertex, v ∉ Set.range N.leaf := by
  by_contra! h
  have eq := Nat.card_congr (Equiv.ofBijective N.leaf ⟨N.leaf.injective, h⟩)
  have := N.card_vertex_add_two
  omega

/-- If `v` is an unlabelled vertex of a network on `X`, its triangle expansion replaces `v` by
three pairwise adjacent tips, attaching each old neighbor to its own tip. Every leaf label stays
on its old vertex. Distinct external neighbors make the inserted triangle isolated.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 3 (`Δ⁺`). -/
def expand {X : Type} (N : UnrootedNetwork X) (v : N.Vertex) (hv : v ∉ Set.range N.leaf) :
    UnrootedNetwork X where
  Vertex := {w : N.Vertex // w ≠ v} ⊕ N.graph.neighborSet v
  finite := by
    classical
    let := Fintype.ofFinite N.Vertex
    exact Finite.of_fintype _
  graph := N.graph.expandToClique v
  connected := N.connected.expandToClique v <| by
    obtain ⟨⟨w⟩, _⟩ := (Nat.card_pos_iff (α := N.graph.neighborSet v)).mp
      (by rw [N.internal_degree v hv]; decide)
    exact ⟨w.val, w.property⟩
  leaf := ⟨fun x => .inl ⟨N.leaf x, fun he => hv ⟨x, he⟩⟩, fun _ _ h =>
    N.leaf.injective (congrArg Subtype.val (Sum.inl.inj h))⟩
  leaf_degree x := (N.graph.card_neighborSet_expandToClique_inl v _).trans (N.leaf_degree x)
  internal_degree
    | .inl z, hz => (N.graph.card_neighborSet_expandToClique_inl v z).trans <| N.internal_degree _
        (by rintro ⟨x, hx⟩; exact hz ⟨x, congrArg Sum.inl (Subtype.ext hx)⟩)
    | .inr j, _ => (N.graph.card_neighborSet_expandToClique_inr v j).trans (N.internal_degree v hv)

/-- Expanding any unlabelled vertex of a finite connected unrooted binary network adds exactly
one to its reticulation number.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5 and Figure 3. -/
theorem reticulation_expand {X : Type}
    (N : UnrootedNetwork X) (v : N.Vertex) (hv : v ∉ Set.range N.leaf) :
    (N.expand v hv).reticulation = N.reticulation + 1 := by
  classical
  let := Fintype.ofFinite N.Vertex
  have hn : Nat.card (N.expand v hv).Vertex = Nat.card N.Vertex + 2 := by
    change Nat.card ({w : N.Vertex // w ≠ v} ⊕ N.graph.neighborSet v) = _
    rw [Nat.card_sum, N.internal_degree v hv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun w => w = v), Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card N.Vertex := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have := (N.expand v hv).card_vertex_add_two
  have := N.card_vertex_add_two
  omega

open WantedExt.Biology.NNIDiameterWanted

/-- A finite network's vertices biject with `Fin |V|`. The choice of numbering only selects
one representative, not another state of the network space.

Sources: Francis, Huber, Moulton and Wu, doi:10.1007/s00285-017-1171-0 (network space);
finite numbering is a representation convention. -/
noncomputable def numbering {X : Type} (N : UnrootedNetwork X) :
    N.Vertex ≃ Fin (Nat.card N.Vertex) := by
  let := Fintype.ofFinite N.Vertex
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

/-- Numbering the vertices of a finite network gives a representative in the network model used
for NNI diameter bounds. The graph is transported along the numbering and leaf labels are
carried along the same bijection.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5; Francis et al.,
*Bounds for phylogenetic network space metrics*, doi:10.1007/s00285-017-1171-0. -/
noncomputable def numbered {X : Type} (N : UnrootedNetwork X) : Network X := by
  classical
  let G := N.graph.comap N.numbering.symm
  let e := SimpleGraph.Iso.comap N.numbering.symm N.graph
  have d (w : Fin (Nat.card N.Vertex)) : G.degree w = Nat.card (N.graph.neighborSet
      (N.numbering.symm w)) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e.mapNeighborSet w)
  let f (x : X) : {w // G.degree w = 1} :=
    ⟨N.numbering (N.leaf x), by rw [d, Equiv.symm_apply_apply, N.leaf_degree]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => N.leaf.injective (N.numbering.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨w, hw⟩
    have h : N.numbering.symm w ∈ Set.range N.leaf := by
      by_contra h
      rw [d, N.internal_degree _ h] at hw
      contradiction
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext (N.numbering.eq_symm_apply.mp hx)⟩
  refine ⟨Nat.card N.Vertex, G, N.connected.map e.symm.toHom e.symm.toEquiv.surjective,
    Equiv.ofBijective f hf, fun w => ?_⟩
  rw [d]
  by_cases h : N.numbering.symm w ∈ Set.range N.leaf
  · obtain ⟨x, hx⟩ := h
    exact Or.inl (hx ▸ N.leaf_degree x)
  · exact Or.inr (N.internal_degree _ h)

/-- Forgetting the numbering keeps the same graph on `Fin N.vertexCount`, the same leaves, and
all their labels. The degree dichotomy gives degree three off the labelled leaves.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2; Francis et al.,
*Bounds for phylogenetic network space metrics*, doi:10.1007/s00285-017-1171-0. -/
def ofNumbered {X : Type} (N : Network X) : UnrootedNetwork X where
  Vertex := Fin N.vertexCount
  graph := N.graph
  connected := N.connected
  leaf := N.label.toEmbedding.trans (Function.Embedding.subtype _)
  leaf_degree x := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact (N.label x).property
  internal_degree w hw := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    refine (N.binary w).resolve_left (fun h => hw ?_)
    exact ⟨N.label.symm ⟨w, h⟩, congrArg Subtype.val (N.label.apply_symm_apply ⟨w, h⟩)⟩

/-- The common network space is the diameter model's quotient of numbered graphs by
isomorphisms preserving each taxon label.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5. -/
abbrev Shape (X : Type) := NetworkClass X

/-- A network on an arbitrary finite vertex type determines the class of its numbered
representative, up to leaf-label-preserving isomorphism.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5. -/
noncomputable def shape {X : Type} (N : UnrootedNetwork X) : Shape X := Quot.mk _ N.numbered

/-- Forgetting the numbering of a representative and taking its shape returns the original
leaf-labelled isomorphism class. Thus all states of the diameter model are represented.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5; derived here for the numbered model. -/
@[simp] theorem shape_ofNumbered {X : Type} (N : Network X) :
    (ofNumbered N).shape = Quot.mk Network.Iso N := by
  let e := (ofNumbered N).numbering
  apply Quot.sound
  refine ⟨SimpleGraph.Iso.comap e.symm N.graph, fun x => ?_⟩
  exact e.symm_apply_apply (N.label x).val

/-- A single NNI between two distinct shapes is adjacency in the diameter model's operation
graph: remove the outer edges of a four-vertex path, insert the absent cross-edges, preserve
all leaf labels, and identify isomorphic representatives.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 1(ii). -/
abbrev NNI {X : Type} : Shape X → Shape X → Prop := (operationGraph (@IsNNIStep X)).Adj

/-- A single NNI between distinct leaf-labelled shapes is reversible.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1. -/
theorem NNI.symm {X : Type} {a b : Shape X} (h : NNI a b) : NNI b a := SimpleGraph.Adj.symm h

private noncomputable def order {X : Type} (s : Shape X) : ℕ :=
  Quot.lift Network.vertexCount (fun A B ⟨e, _⟩ => by simpa using Fintype.card_congr e.toEquiv) s

private theorem order_eq_of_step {X : Type} {A B : Network X} (h : IsNNIStep A B) :
    A.vertexCount = B.vertexCount := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := h
  simpa using Fintype.card_congr e.toEquiv

private theorem order_eq_of_path {X : Type} {a b : Shape X} (p : Relation.ReflTransGen NNI a b) :
    order a = order b := by
  have one {s t : Shape X} (h : NNI s t) : order s = order t := by
    rcases h.2 with ⟨A, B, rfl, rfl, step⟩ | ⟨A, B, rfl, rfl, step⟩
    · exact order_eq_of_step step
    · exact (order_eq_of_step step).symm
  induction p with
  | refl => rfl
  | tail _ h ih => exact ih.trans (one h)

/-- Any finite path of NNIs between networks on the same leaf set preserves cycle rank.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1, 5. -/
theorem reticulation_eq_of_nni_path {X : Type} {A B : UnrootedNetwork X}
    (p : Relation.ReflTransGen NNI A.shape B.shape) : A.reticulation = B.reticulation :=
  (A.card_vertex_eq_iff B).mp (order_eq_of_path p)

/-- A positive triangle step is an expansion in the shared diameter model. Its inverse map
has a three-vertex clique over one cubic vertex and singleton fibers elsewhere, recovers all
adjacencies between distinct old vertices, and fixes all leaf labels.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1 and Figure 3. -/
def Triangle {X : Type} (s t : Shape X) : Prop := ∃ A B : Network X,
  Quot.mk Network.Iso A = s ∧ Quot.mk Network.Iso B = t ∧ IsTriangleExpansion A B

private def collapse {V : Type} {G : SimpleGraph V} (v : V) :
    {w : V // w ≠ v} ⊕ G.neighborSet v → V := Sum.elim Subtype.val (fun _ => v)

private theorem collapse_adj {V : Type} (G : SimpleGraph V) (v x y : V) :
    G.Adj x y ↔ x ≠ y ∧ ∃ a b, collapse (G := G) v a = x ∧ collapse v b = y ∧
      (G.expandToClique v).Adj a b := by
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    by_cases hx : x = v
    · subst x
      exact ⟨.inr ⟨y, h⟩, .inl ⟨y, h.ne.symm⟩, rfl, rfl, rfl⟩
    by_cases hy : y = v
    · subst y
      exact ⟨.inl ⟨x, hx⟩, .inr ⟨x, h.symm⟩, rfl, rfl, rfl⟩
    · exact ⟨.inl ⟨x, hx⟩, .inl ⟨y, hy⟩, rfl, rfl, h⟩
  · rintro ⟨hne, a | j, b | k, rfl, rfl, hab⟩
    · exact hab
    · change G.Adj a.val v
      rw [show a.val = k.val from hab]
      exact G.adj_symm k.property
    · change G.Adj v b.val
      rw [← show j.val = b.val from hab]
      exact j.property
    · exact (hne rfl).elim

/-- Expanding any unlabelled vertex is one positive triangle step of the numbered-network model:
collapsing its three tips recovers the original graph and all its taxon labels.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 3. -/
theorem triangle_expand {X : Type} (N : UnrootedNetwork X) (v : N.Vertex)
    (hv : v ∉ Set.range N.leaf) : Triangle N.shape (N.expand v hv).shape := by
  classical
  let M := N.expand v hv
  let e := N.numbering
  let d := M.numbering
  let f (w : Fin (Nat.card M.Vertex)) := e (collapse (G := N.graph) v (d.symm w))
  have fp (a : M.Vertex) : f (d a) = e (collapse (G := N.graph) v a) := by simp [f]
  have hadj (a b : M.Vertex) : M.numbered.graph.Adj (d a) (d b) ↔ M.graph.Adj a b := by
    change M.graph.Adj (d.symm (d a)) (d.symm (d b)) ↔ _
    simp
  refine ⟨N.numbered, M.numbered, rfl, rfl, e v, ?_, f, ?_, ?_, ?_, ?_, ?_⟩
  · refine (N.numbered.binary _).resolve_left (fun h => ?_)
    obtain ⟨x, hx⟩ := N.numbered.label.surjective ⟨_, h⟩
    exact hv ⟨x, e.injective (congrArg Subtype.val hx)⟩
  · let g (j : N.graph.neighborSet v) : ↥(f ⁻¹' {e v}) := ⟨d (.inr j), fp _⟩
    have bij : Function.Bijective g := by
      refine ⟨fun i j h => Sum.inr.inj (d.injective (congrArg Subtype.val h)), ?_⟩
      rintro ⟨z, hz⟩
      obtain ⟨a | j, rfl⟩ := d.surjective z
      · exact (a.property (e.injective ((fp _).symm.trans hz))).elim
      · exact ⟨j, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective g bij)).symm.trans (N.internal_degree v hv)
  · intro w hw
    obtain ⟨b, rfl⟩ := e.surjective w
    have hb : b ≠ v := fun h => hw (congrArg e h)
    refine ⟨d (.inl ⟨b, hb⟩), fp _, ?_⟩
    intro z hz
    obtain ⟨a | j, rfl⟩ := d.surjective z
    · exact congrArg (fun x => d (Sum.inl x)) (Subtype.ext (e.injective ((fp _).symm.trans hz)))
    · exact (hw (hz.symm.trans (fp _))).elim
  · intro a b ha hb hab
    obtain ⟨a | j, rfl⟩ := d.surjective a
    · exact (a.property (e.injective ((fp _).symm.trans ha))).elim
    obtain ⟨b | k, rfl⟩ := d.surjective b
    · exact (b.property (e.injective ((fp _).symm.trans hb))).elim
    exact (hadj _ _).mpr (show j ≠ k from fun h => hab (congrArg (fun i => d (Sum.inr i)) h))
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change N.graph.Adj (e.symm (e x)) (e.symm (e y)) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply, collapse_adj N.graph v]
    constructor
    · rintro ⟨hne, a, b, ha, hb, h⟩
      exact ⟨e.injective.ne hne, d a, d b, (fp a).trans (congrArg e ha),
        (fp b).trans (congrArg e hb), (hadj a b).mpr h⟩
    · rintro ⟨hne, a, b, ha, hb, h⟩
      obtain ⟨a, rfl⟩ := d.surjective a
      obtain ⟨b, rfl⟩ := d.surjective b
      exact ⟨fun he => hne (congrArg e he), a, b, e.injective ((fp _).symm.trans ha),
        e.injective ((fp _).symm.trans hb), (hadj _ _).mp h⟩
  · intro x
    exact fp (M.leaf x)

/-- A network step is one NNI, one triangle expansion, or the inverse of one triangle expansion
(the contraction of an isolated triangle).

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§1–2 and Figure 3. -/
def Move {X : Type} (s t : Shape X) : Prop := NNI s t ∨ Triangle s t ∨ Triangle t s

private theorem reverseNNI {X : Type} {s t : Shape X} (p : Relation.ReflTransGen NNI s t) :
    Relation.ReflTransGen NNI t s := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (r := @NNI X) h.symm).trans ih

/-- On the unrooted networks with a fixed leaf set, assume NNI connects all rank-zero networks;
that a positive-rank network can reach a triangle expansion by NNI; that two triangle expansions
of the same shape are NNI-connected; and that a single NNI on the unexpanded shape lifts to an
NNI path between expansions, starting at any prescribed expansion. Then NNI connects any two
networks with equal vertex count. The proof inducts on their common reticulation number.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observations 1–3 and the induction
on pp. 15–16. -/
theorem nni_connected_of_triangle_reductions {X : Type}
    (trees : ∀ A B : UnrootedNetwork X, A.reticulation = 0 → B.reticulation = 0 →
      Relation.ReflTransGen NNI A.shape B.shape)
    (expose : ∀ A : UnrootedNetwork X, 0 < A.reticulation →
      ∃ (P : UnrootedNetwork X) (v : P.Vertex) (hv : v ∉ Set.range P.leaf),
        Relation.ReflTransGen NNI A.shape (P.expand v hv).shape)
    (slide : ∀ a u v : Shape X, Triangle a u → Triangle a v → Relation.ReflTransGen NNI u v)
    (lift : ∀ a b u : Shape X, Triangle a u → NNI a b →
      ∃ v, Triangle b v ∧ Relation.ReflTransGen NNI u v)
    (N M : UnrootedNetwork X) (h : Nat.card N.Vertex = Nat.card M.Vertex) :
    Relation.ReflTransGen NNI N.shape M.shape := by
  have liftPath {a b : Shape X} (p : Relation.ReflTransGen NNI a b) {u : Shape X}
      (hu : Triangle a u) : ∃ v, Triangle b v ∧ Relation.ReflTransGen NNI u v := by
    induction p with
    | refl => exact ⟨u, hu, .refl⟩
    | tail _ step ih =>
      obtain ⟨z, hz, path⟩ := ih
      obtain ⟨w, hw, hop⟩ := lift _ _ z hz step
      exact ⟨w, hw, path.trans hop⟩
  have aux (i : ℕ) (A B : UnrootedNetwork X) (hA : A.reticulation = i)
      (hB : B.reticulation = i) : Relation.ReflTransGen NNI A.shape B.shape := by
    induction i generalizing A B with
    | zero => exact trees A B hA hB
    | succ i ih =>
      obtain ⟨P, v, hv, pv⟩ := expose A (by omega)
      obtain ⟨Q, w, hw, qw⟩ := expose B (by omega)
      have hr := reticulation_eq_of_nni_path pv
      have hs := reticulation_eq_of_nni_path qw
      rw [reticulation_expand] at hr hs
      have base := ih P Q (by omega) (by omega)
      obtain ⟨z, hz, lifted⟩ := liftPath base
        (triangle_expand P v hv)
      have last := slide _ _ _ hz (triangle_expand Q w hw)
      exact pv.trans (lifted.trans (last.trans (reverseNNI qw)))
  exact aux N.reticulation N M rfl ((N.card_vertex_eq_iff M).mp h).symm

private theorem pad {X : Type} (N : UnrootedNetwork X) (hX : 3 ≤ Nat.card X) (k : ℕ) :
    ∃ M : UnrootedNetwork X, M.reticulation = N.reticulation + k ∧
      Relation.ReflTransGen Triangle N.shape M.shape := by
  induction k with
  | zero => exact ⟨N, by omega, .refl⟩
  | succ k ih =>
    obtain ⟨M, hr, hp⟩ := ih
    obtain ⟨v, hv⟩ := M.exists_internal hX
    refine ⟨M.expand v hv, ?_, hp.tail (triangle_expand M v hv)⟩
    rw [reticulation_expand, hr]
    omega

/-- For a fixed taxon set `X` of at least three elements, suppose NNI paths connect every pair
of unrooted binary networks on `X` with equal vertex count. Then every pair on `X`, with no
restriction on vertex count, is connected by NNI and triangle moves. The proof expands to a
common tier and reverses the expansions at the other end.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorems 3–4 and §5; the implication via
upward triangle expansions is derived here. -/
theorem moves_connected_of_nni_connected {X : Type} (hX : 3 ≤ Nat.card X)
    (htier : ∀ A B : UnrootedNetwork X, Nat.card A.Vertex = Nat.card B.Vertex →
      Relation.ReflTransGen NNI A.shape B.shape) (N M : UnrootedNetwork X) :
    Relation.ReflTransGen Move N.shape M.shape := by
  obtain ⟨A, hA, p⟩ := N.pad hX M.reticulation
  obtain ⟨B, hB, q⟩ := M.pad hX N.reticulation
  have eq := (A.card_vertex_eq_iff B).mpr (by omega)
  have left := Relation.ReflTransGen.mono (p := @Move X) (fun _ _ h => Or.inr (Or.inl h)) _ _ p
  have mid := Relation.ReflTransGen.mono (p := @Move X) (fun _ _ h => Or.inl h) _ _ (htier A B eq)
  have rev {a b : Shape X} (r : Relation.ReflTransGen Triangle a b) :
      Relation.ReflTransGen Move b a := by
    induction r with
    | refl => exact .refl
    | tail _ h ih =>
      exact (Relation.ReflTransGen.single (r := @Move X) (Or.inr (Or.inr h))).trans ih
  exact left.trans (mid.trans (rev q))

private theorem mem_tier_iff {X : Type} [Fintype X] {i : ℕ} {a : Shape X} :
    a ∈ tier X i ↔ order a = 2 * (Fintype.card X + i - 1) := by
  constructor
  · rintro ⟨N, rfl, hn⟩
    exact hn
  · induction a using Quot.inductionOn with
    | _ N => exact fun h => ⟨N, rfl, h⟩

/-- For a finite leaf set `X` of at least three taxa, a network represents a vertex in tier
`i` of the diameter graph if and only if its reticulation number (cycle rank) equals `i`.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5; Francis et al.,
doi:10.1007/s00285-017-1171-0 (tier by vertex count). -/
theorem shape_mem_tier_iff {X : Type} [Fintype X] (hX : 3 ≤ Nat.card X)
    (N : UnrootedNetwork X) (i : ℕ) : N.shape ∈ tier X i ↔ N.reticulation = i := by
  rw [mem_tier_iff]
  change Nat.card N.Vertex = 2 * (Fintype.card X + i - 1) ↔ N.reticulation = i
  have h := N.card_vertex_add_two
  rw [Nat.card_eq_fintype_card (α := X)] at hX h
  omega

/-- In the numbered-network tier of order `2 (|X| + i - 1)`, two states are joined by a graph
walk exactly when their underlying shapes are joined by finitely many NNIs. No restriction on
intermediate states needs to be imposed separately: NNI preserves the order.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §§4–5; Francis et al.,
doi:10.1007/s00285-017-1171-0. -/
theorem tierGraph_reachable_iff {X : Type} [Fintype X] (i : ℕ) (a b : tier X i) :
    (tierGraph X i).Reachable a b ↔ Relation.ReflTransGen NNI a.val b.val := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift Subtype.val (fun _ _ h => h) _ _
      (((tierGraph X i).reachable_iff_reflTransGen a b).mp h)
  · intro p
    have aux {s t : Shape X} (q : Relation.ReflTransGen NNI s t) (hs : s ∈ tier X i) :
        ∃ ht : t ∈ tier X i, (tierGraph X i).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
      induction q with
      | refl => exact ⟨hs, .rfl⟩
      | tail _ h ih =>
        obtain ⟨hy, reach⟩ := ih
        have hz := mem_tier_iff.mpr ((order_eq_of_path (.single h)).symm.trans (mem_tier_iff.mp hy))
        exact ⟨hz, reach.trans ((show (tierGraph X i).Adj ⟨_, hy⟩ ⟨_, hz⟩ from h).reachable)⟩
    exact (aux p a.property).choose_spec

private theorem networkGraph_adj_iff {X : Type} {a b : Shape X} :
    (networkGraph X).Adj a b ↔ a ≠ b ∧ Move a b := by
  constructor
  · intro h
    have hne := h.1
    refine ⟨hne, ?_⟩
    rcases h.2 with ⟨N, M, hN, hM, h | h⟩ | ⟨N, M, hN, hM, h | h⟩
    · exact Or.inl ⟨‹a ≠ b›, Or.inl ⟨N, M, hN, hM, h⟩⟩
    · exact Or.inr (Or.inl ⟨N, M, hN, hM, h⟩)
    · exact Or.inl ⟨‹a ≠ b›, Or.inr ⟨N, M, hN, hM, h⟩⟩
    · exact Or.inr (Or.inr ⟨N, M, hN, hM, h⟩)
  · rintro ⟨hne, hn | h | h⟩
    · rcases hn.2 with ⟨N, M, hN, hM, s⟩ | ⟨N, M, hN, hM, s⟩
      · exact ⟨hne, Or.inl ⟨N, M, hN, hM, Or.inl s⟩⟩
      · exact ⟨hne, Or.inr ⟨N, M, hN, hM, Or.inl s⟩⟩
    · obtain ⟨N, M, hN, hM, s⟩ := h
      exact ⟨hne, Or.inl ⟨N, M, hN, hM, Or.inr s⟩⟩
    · obtain ⟨N, M, hN, hM, s⟩ := h
      exact ⟨hne, Or.inr ⟨N, M, hN, hM, Or.inr s⟩⟩

/-- In the shared whole-network graph, two network classes are joined by a walk exactly when
there is a finite sequence of NNIs and triangle expansions or contractions between them.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 4 and §5; Francis et al.,
doi:10.1007/s00285-017-1171-0. -/
theorem networkGraph_reachable_iff {X : Type} (a b : Shape X) :
    (networkGraph X).Reachable a b ↔ Relation.ReflTransGen Move a b := by
  constructor
  · intro h
    exact Relation.ReflTransGen.mono (fun _ _ s => (networkGraph_adj_iff.mp s).2) _ _
      (((networkGraph X).reachable_iff_reflTransGen a b).mp h)
  · intro p
    induction p with
    | refl => exact .rfl
    | @tail c d _ h ih =>
      by_cases e : c = d
      · exact e ▸ ih
      · exact ih.trans (networkGraph_adj_iff.mpr ⟨e, h⟩).reachable

/-- If every positive-rank network on `X` can reach a triangle expansion by NNI, every unrooted
binary network on `X` can be constructed from a tree on `X` using only NNIs and positive
triangle expansions. No triangle contraction occurs in the resulting construction.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 1 and Theorem 3, Observation 1. -/
theorem exists_tree_positive_path_of_exposure {X : Type}
    (expose : ∀ A : UnrootedNetwork X, 0 < A.reticulation →
      ∃ (P : UnrootedNetwork X) (v : P.Vertex) (hv : v ∉ Set.range P.leaf),
        Relation.ReflTransGen NNI A.shape (P.expand v hv).shape) (N : UnrootedNetwork X) :
    ∃ T : UnrootedNetwork X, T.graph.IsTree ∧
      Relation.ReflTransGen (fun a b => NNI a b ∨ Triangle a b) T.shape N.shape := by
  have aux (i : ℕ) (A : UnrootedNetwork X) (hi : A.reticulation = i) :
      ∃ T : UnrootedNetwork X, T.graph.IsTree ∧
        Relation.ReflTransGen (fun a b => NNI a b ∨ Triangle a b) T.shape A.shape := by
    induction i generalizing A with
    | zero => exact ⟨A, A.reticulation_eq_zero_iff_isTree.mp hi, .refl⟩
    | succ i ih =>
      obtain ⟨P, v, hv, h⟩ := expose A (by omega)
      have hn := reticulation_eq_of_nni_path h
      rw [reticulation_expand] at hn
      obtain ⟨T, ht, p⟩ := ih P (by omega)
      exact ⟨T, ht, (p.tail (Or.inr (triangle_expand P v hv))).trans
        (Relation.ReflTransGen.mono (fun _ _ s => Or.inl s) _ _ (reverseNNI h))⟩
  exact aux _ N rfl

/-- On a fixed finite taxon set, suppose equal-order networks are NNI-connected. Then every two
vertices of each diameter-model tier graph are connected by a walk in that tier graph.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3 and §5. -/
theorem tierGraph_preconnected_of_nni {X : Type} [Fintype X]
    (h : ∀ A B : UnrootedNetwork X, Nat.card A.Vertex = Nat.card B.Vertex →
      Relation.ReflTransGen NNI A.shape B.shape) (i : ℕ) : (tierGraph X i).Preconnected := by
  intro a b
  obtain ⟨A, ha, na⟩ := a.property
  obtain ⟨B, hb, nb⟩ := b.property
  apply (tierGraph_reachable_iff i a b).mpr
  have hn : Nat.card (ofNumbered A).Vertex = Nat.card (ofNumbered B).Vertex := by
    simpa only [ofNumbered, Nat.card_fin] using na.trans nb.symm
  simpa only [shape_ofNumbered, ha, hb] using h (ofNumbered A) (ofNumbered B) hn

/-- Suppose every two unrooted binary networks on `X` are joined by NNI and triangle moves.
Then every two vertices of the diameter model's whole-network graph are joined by a walk.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 4 and §5. -/
theorem networkGraph_preconnected_of_moves {X : Type}
    (h : ∀ A B : UnrootedNetwork X, Relation.ReflTransGen Move A.shape B.shape) :
    (networkGraph X).Preconnected := by
  intro a b
  induction a using Quot.inductionOn with
  | _ A =>
    induction b using Quot.inductionOn with
    | _ B =>
      apply (networkGraph_reachable_iff _ _).mpr
      simpa only [shape_ofNumbered] using h (ofNumbered A) (ofNumbered B)

end UnrootedNetwork
end Phylogenetics
