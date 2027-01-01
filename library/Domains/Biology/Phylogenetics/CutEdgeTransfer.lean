/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.LevelOneDisplayHypercubes
public import MathlibExt.Combinatorics.Graph.WeightedCactus

/-!
# Cut edge transfer on rooted and semi-directed networks

The vertex and edge names come from the rooted partner. Each pool has one extra name,
`none`, for the planted root or its outgoing edge. Deletion frees names for reuse.
A tip marks an end directed into its vertex. Suppressing two parallel edges can therefore
give a loop with a marked end. Network comparisons allow permutations of both pools.

A transfer has a common intermediate network. Reading the second suppression backwards
subdivides the chosen edge in the component left behind.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.CutEdgeTransfer

open TreeOfBlobs

/-- A labelled multigraph with marks at directed ends. Only the vertices and edges present in
`graph` are in use. The same data represent intermediate disconnected graphs. -/
structure Network (X V E : Type*) where
  /-- The underlying undirected multigraph. -/
  graph : Graph (Option V) (Option E)
  /-- `tip e v` marks an arrowhead at the end of `e` incident with `v`. -/
  tip : Option E → Option V → Prop
  /-- Vertex carrying each taxon. -/
  leaf : X → Option V

variable {X V E : Type*}

namespace Network

variable (G H : Network X V E)

/-- Isomorphism of representatives in the same name pools, preserving all incidences,
directions and taxon labels. Permutations may also rename unused coordinates. -/
def Isomorphic : Prop :=
  ∃ (p : Equiv.Perm (Option V)) (q : Equiv.Perm (Option E)),
    (∀ x, x ∈ G.graph.vertexSet ↔ p x ∈ H.graph.vertexSet) ∧
    (∀ e x y, G.graph.IsLink e x y ↔ H.graph.IsLink (q e) (p x) (p y)) ∧
    (∀ e x, G.tip e x ↔ H.tip (q e) (p x)) ∧ ∀ a, p (G.leaf a) = H.leaf a

/-- Remove one edge and its marks, retaining both endpoint vertices. -/
def cut (e : Option E) : Network X V E where
  graph := G.graph.deleteEdges {e}
  tip f x := f ≠ e ∧ G.tip f x
  leaf := G.leaf

/-- Suppress an unlabelled vertex `u` of degree two, replacing its edges by `d`. Its neighbours
`x,y` may coincide. The new edge inherits the marks at the two outer ends. In reverse this
relation subdivides `d`, with the marks at the new vertex determined by the network type. -/
def Suppresses (u : Option V) (d : Option E) : Prop :=
  ∃ a b x y, a ≠ b ∧ x ≠ u ∧ y ≠ u ∧ u ∉ Set.range G.leaf ∧
    G.graph.IsLink a u x ∧ G.graph.IsLink b u y ∧
    (∀ f, G.graph.Inc f u → f = a ∨ f = b) ∧
    (d ∈ G.graph.edgeSet → d = a ∨ d = b) ∧
    H.leaf = G.leaf ∧ H.graph.vertexSet = G.graph.vertexSet \ {u} ∧
    (∀ f s t, H.graph.IsLink f s t ↔
      (f ≠ a ∧ f ≠ b ∧ G.graph.IsLink f s t) ∨
      (f = d ∧ ((s = x ∧ t = y) ∨ (s = y ∧ t = x)))) ∧
    ∀ f z, H.tip f z ↔ (f ≠ a ∧ f ≠ b ∧ G.tip f z) ∨
      (f = d ∧ ((z = x ∧ G.tip a x) ∨ (z = y ∧ G.tip b y)))

/-- Cut the bridge from `u` to `v` and suppress `u`. In the resulting graph subdivide an edge
outside the component of `v` by `w` and attach `v` there. The caller specifies the marks on the
old and new attachment edges `e,f` and the tree-vertex conditions. -/
def Moves (u v w : Option V) (e f : Option E) : Prop :=
  G.graph.IsLink e u v ∧ G.graph.IsBridge e ∧ H.graph.IsLink f w v ∧
    ∃ K : Network X V E, ∃ c d z,
      (G.cut e).Suppresses K u c ∧ (H.cut f).Suppresses K w d ∧
      K.graph.Inc d z ∧ ¬ Relation.ReflTransGen K.graph.Adj z v

end Network

variable [Finite V] [Finite E]

/-- Add a root with one outgoing edge above a rooted binary phylogenetic network.
The exceptional one-edge network has one taxon, one old vertex and no old edges.
In both constructors the leaf set is finite by injection into the finite vertex set. -/
inductive Planted (X V E : Type*) [Finite V] [Finite E] where
  /-- The old root becomes a tree vertex of in-degree one and out-degree two. -/
  | binary (N : RootedBinaryNetwork X V E)
  /-- The stem ends directly at the unique labelled leaf. -/
  | single (v : V) (onlyVertex : ∀ w, w = v) (noEdges : IsEmpty E)
      (oneLabel : Nonempty X ∧ Subsingleton X)

namespace Planted

variable (P : Planted X V E)

/-- The child of the planted root. -/
def child : V :=
  match P with
  | .binary N => N.root
  | .single v .. => v

/-- The parent of an edge, with `none` denoting the stem and its source. -/
def parent : Option E → Option V
  | none => none
  | some e =>
    match P with
    | .binary N => some (N.src e)
    | .single _ _ h _ => (h.false e).elim

/-- The vertex reached by an edge, with the stem reaching the old root. -/
def target : Option E → Option V
  | none => some P.child
  | some e =>
    match P with
    | .binary N => some (N.tgt e)
    | .single _ _ h _ => (h.false e).elim

/-- All arcs of the planted network, including parallel arcs with distinct names. -/
def view : Network X V E where
  graph := {
    vertexSet := Set.univ
    IsLink e x y := (P.parent e = x ∧ P.target e = y) ∨ (P.parent e = y ∧ P.target e = x)
    isLink_symm _ _ := ⟨fun _ _ h ↦ Or.symm h⟩
    eq_or_eq_of_isLink_of_isLink := by
      rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> tauto
    left_mem_of_isLink _ _ _ _ := trivial }
  tip e v := P.target e = v
  leaf a := match P with
    | .binary N => some (N.leaf a)
    | .single v .. => some v

/-- Planting preserves exactly the old links of `RootedBinaryNetwork.toGraph`. -/
theorem view_isLink (N : RootedBinaryNetwork X V E) (e : E) (x y : V) :
    (binary N).view.graph.IsLink (some e) (some x) (some y) ↔ N.toGraph.IsLink e x y := by
  simp [view, parent, target, RootedBinaryNetwork.toGraph]

/-- Delete the planted root and retain just the directions into reticulations, before
suppressing the old root. -/
def trimmed : Network X V E where
  graph := P.view.graph.deleteVerts {none}
  tip e v := match P, e with
    | .binary N, some f => N.IsHybridEdge f ∧ some (N.tgt f) = v
    | _, _ => False
  leaf := P.view.leaf

/-- A surviving edge has a marked child precisely when it is a hybrid edge in the
sense of `RootedBinaryNetwork.IsHybridEdge`. -/
theorem trimmed_tip_iff (N : RootedBinaryNetwork X V E) (e : E) :
    (binary N).trimmed.tip (some e) (some (N.tgt e)) ↔ N.IsHybridEdge e :=
  ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-- The semi-directed representative formed with the partner's names. Only a binary
partner has a degree-two vertex to suppress after deletion of the planted root. -/
def Forms (G : Network X V E) : Prop :=
  match P with
  | .binary N => ∃ d, P.trimmed.Suppresses G (some N.root) d
  | .single .. => G = P.trimmed

/-- A rooted partner of a semi-directed network up to labelled isomorphism. -/
def IsPartner (G : Network X V E) : Prop :=
  ∃ H, P.Forms H ∧ H.Isomorphic G

/-- A non-leaf with one incoming arc in the planted network, hence a tree vertex. -/
def IsTreeVertex (u : Option V) : Prop :=
  u ∉ Set.range P.view.leaf ∧ ∃! e, P.target e = u

/-- A tree vertex `u` parents `v`, or the two are children of the planted root's child
along cut edges. The test is made in the partner supplying the common vertex names. -/
def Eligible (u v : Option V) : Prop :=
  P.IsTreeVertex u ∧
    ((∃ e, P.parent e = u ∧ P.target e = v) ∨
     (∃ a b, P.parent a = some P.child ∧ P.target a = u ∧ P.view.graph.IsBridge a ∧
       P.parent b = some P.child ∧ P.target b = v ∧ P.view.graph.IsBridge b))

/-- Level one means vertex-disjoint cycles of length at least three. The extra stem
cannot occur in a cycle, so the binary case uses `RootedBinaryNetwork.IsLevelOne`. -/
def IsLevelOne : Prop :=
  match P with
  | .binary N => N.IsLevelOne
  | .single .. => True

end Planted

namespace Network

variable (G : Network X V E)

/-- A semi-directed network admits some rooted partner. -/
def IsSemidirected : Prop :=
  ∃ P : Planted X V E, P.IsPartner G

/-- A semi-directed network of level one has a partner of level one. -/
def IsSemidirectedLevelOne : Prop :=
  ∃ P : Planted X V E, P.IsPartner G ∧ P.IsLevelOne

/-- Cycles as edge sets, adjoining loops to the cycles of length at least two from
`WeightedCactus.IsCycle`. -/
def IsCycle (C : Set (Option E)) : Prop :=
  WeightedCactus.IsCycle G.graph C ∨ ∃ e x, G.graph.IsLoopAt e x ∧ C = {e}

/-- No vertex is incident with edges of two distinct cycles. -/
def DisjointCycles : Prop :=
  ∀ C D, G.IsCycle C → G.IsCycle D →
    ∀ x e f, e ∈ C → f ∈ D → G.graph.Inc e x → G.graph.Inc f x → C = D

/-- Number of different cycle edge sets of length `k`, including loops when `k = 1`.
As with `Set.ncard`, the count is zero if there are infinitely many such sets. -/
noncomputable def cycleCount (k : ℕ) : ℕ :=
  {C | G.IsCycle C ∧ C.ncard = k}.ncard

/-- In an almost level-one semi-directed network, cycles are vertex-disjoint. The short
ones are at most two digons with no loops, or at most one loop with no digons. -/
def IsSemidirectedAlmostLevelOne : Prop :=
  G.IsSemidirected ∧ G.DisjointCycles ∧
    ((G.cycleCount 2 ≤ 2 ∧ G.cycleCount 1 = 0) ∨
      (G.cycleCount 1 ≤ 1 ∧ G.cycleCount 2 = 0))

end Network

/-- A planted network is almost level one when cycles are vertex-disjoint and at most
one of them uses a parallel pair. Acyclicity precludes loops. -/
def Planted.IsAlmostLevelOne (P : Planted X V E) : Prop :=
  P.view.DisjointCycles ∧ P.view.cycleCount 2 ≤ 1

/-- A rooted cut edge transfer from `P` to `Q`, up to isomorphism. The cut edge runs from
a tree vertex to `v`, and the new edge runs from the subdivision vertex to `v`.

Source: Simone Linz and Kristina Wicke, "Exploring spaces of semi-directed level-1 networks",
Journal of Mathematical Biology 87 (2023), 70, <https://doi.org/10.1007/s00285-023-02004-5>;
numbering as in arXiv:2301.10818: Section 3 (Lemmas 3.1–3.2, CET definition), Section 4
(Lemmas 4.3–4.4, Theorem 4.5), Section 5.1 (Theorem 5.1, Lemma 5.2) (not read; unverified). -/
def RootedTransfer (P Q : Planted X V E) : Prop :=
  ∃ H, Q.view.Isomorphic H ∧ ∃ u v w e f,
    P.IsTreeVertex u ∧ P.parent e = u ∧ P.target e = v ∧
    P.view.Moves H u v w e f ∧ H.tip f v ∧ (∃! a, H.tip a w)

/-- A semi-directed cut edge transfer up to isomorphism. A partner witnesses either
parenthood or two cut edges from the child of the planted root. After suppression the
new attachment is undirected and its subdivision vertex carries no incoming tips.

Source: Simone Linz and Kristina Wicke, "Exploring spaces of semi-directed level-1 networks",
Journal of Mathematical Biology 87 (2023), 70, <https://doi.org/10.1007/s00285-023-02004-5>;
numbering as in arXiv:2301.10818: Section 3 (Lemmas 3.1–3.2, CET definition), Section 4
(Lemmas 4.3–4.4, Theorem 4.5), Section 5.1 (Theorem 5.1, Lemma 5.2) (not read; unverified). -/
def SemidirectedTransfer (G H : Network X V E) : Prop :=
  H.IsSemidirected ∧ ∃ P : Planted X V E, ∃ A B, P.Forms A ∧ A.Isomorphic G ∧
    B.Isomorphic H ∧ ∃ u v w e f, P.Eligible u v ∧ A.Moves B u v w e f ∧
      (∀ a, ¬ B.tip a w) ∧ ¬ B.tip f v

end Domains.Biology.Phylogenetics.CutEdgeTransfer
