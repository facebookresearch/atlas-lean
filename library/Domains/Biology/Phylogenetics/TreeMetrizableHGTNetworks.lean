/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Tree-metrizable HGT networks

Hendriksen and Francis study horizontal gene transfer (HGT) networks: rooted binary phylogenetic
networks whose arcs are split into tree arcs, which form the underlying tree, and transfer arcs,
which join two points of the underlying tree at the same time. Keeping one of the two arcs into
every reticulation vertex gives a displayed tree. Given positive lengths on the tree arcs and
reticulation probabilities, with the choices at different reticulation vertices independent, the
network carries the average of the path-length distances of its displayed trees, each weighted by
its probability; transfer arcs have length zero. The network is $T$-metrizable when, for some such
lengths and probabilities, this average is the path-length distance of the tree $T$ for some
positive arc lengths, and tree-metrizable when it is $T$-metrizable for some tree $T$.

This file defines these notions, together with the objects that the source's results about them
use: non-trivial transfer arcs, HGT-connected arcs, leaf-grafts, caterpillar networks, the height
of a tree, biconnected components, level-2 networks and minimal support networks. It proves that
a caterpillar network on $n$ leaves has $n - 2$ non-trivial transfer arcs; the other results are
stated in `WantedExt.Biology.Phylogenetics.TreeMetrizableHGTNetworksWanted`.

## Main definitions

* `HGTNetwork`: an HGT network on a taxon set (Definition 2.3).
* `HGTNetwork.IsAdmissible`, `HGTNetwork.networkDist`: arc lengths, reticulation probabilities
  and the weighted distance they give (Section 2.3).
* `HGTNetwork.IsMetrizableOn`, `HGTNetwork.IsTreeMetrizable`: $T$-metrizable and tree-metrizable
  networks (Definition 2.5).
* `HGTNetwork.Displays`: the trees a network displays, compared by their clusters.
* `HGTNetwork.IsNontrivialTransfer`, `HGTNetwork.nontrivialCount`: non-trivial transfer arcs
  (Definition 2.7).
* `HGTNetwork.HGTConnected`: HGT-connected arcs of the underlying tree (Definition 6.1).
* `HGTNetwork.IsLeafGraft`: leaf-grafts (Definition 4.1).
* `HGTNetwork.IsCaterpillarNetwork`: caterpillar networks (Definition 5.2).
* `HGTNetwork.IsLevelTwo`, `HGTNetwork.IsMinimalSupportNetwork`: level-2 networks and minimal
  support networks of biconnected components (Definitions 6.3 and 6.4).

## Main results

* `HGTNetwork.IsCaterpillarNetwork.nontrivialCount_eq`: a caterpillar network on $n$ leaves has
  exactly $n - 2$ non-trivial transfer arcs.

## Implementation notes

* An HGT network extends the rooted binary phylogenetic networks of
  `Domains.Biology.Phylogenetics.TreeOfBlobs` by the set of transfer arcs, the conditions on
  them and the time function. That structure allows two arcs with the same tail and head; in an
  HGT network there are none (`HGTNetwork.eq_of_src_eq_of_tgt_eq`), as in the digraphs of the
  source.
* A choice of parents $K$ keeps exactly one arc into every vertex other than the root: the arcs
  left when one of the two arcs into each reticulation vertex is deleted. They form the displayed
  tree of that choice before its unlabelled leaves are removed and its vertices with one parent
  and one child are suppressed. The tree arcs form a choice of parents
  (`HGTNetwork.isChoice_treeArcs`), whose displayed tree is the underlying tree; for a tree, so
  does the set of all arcs (`HGTNetwork.IsTree.isChoice_univ`).
* For a choice of parents $K$, `HGTNetwork.pathArcs` gives the arcs of the path from the root to
  a vertex in the displayed tree, and `HGTNetwork.displayedDist` the length of the path between two
  leaves, with the lengths $w$ on tree arcs and length zero on transfer arcs: the source gives
  lengths on tree arcs only (p. 5) and treats transfers as instantaneous (p. 2). For admissible
  probabilities, `HGTNetwork.choiceWeight`
  is the probability of the choice when the reticulation vertices choose their parents
  independently.
* Rooted trees are compared through their clusters, the sets of leaves below their vertices
  (`HGTNetwork.clusters`), and unrooted trees through their splits (`HGTNetwork.splits`). A tree
  is an HGT network without transfer arcs; its height is the number of arcs of a longest path from
  its root to a leaf. A tree has the set of all its arcs as its only choice of parents
  (`HGTNetwork.IsTree.isChoice_iff_eq_univ`), displays itself (`HGTNetwork.IsTree.displays_self`)
  and is metrizable on itself (`HGTNetwork.IsTree.isMetrizableOn_self`).
* An arc of the underlying tree, a maximal path of tree arcs through vertices with a single child
  along tree arcs, is named by the set of leaves below it, the set of taxa whose leaf descends
  along tree arcs from any vertex of the path. Two arcs share an end in the unrooted tree obtained
  by suppressing the root, as the source reads adjacency (p. 7), exactly in the cases listed in
  `HGTNetwork.AdjacentArcs`.
* Biconnected components are defined as the page reads Definition 6.3: maximal connected
  subgraphs of the underlying multigraph that stay connected after the removal of any one of their
  arcs. They are its blobs, the maximal connected subgraphs that contain none of its cut edges
  (`HGTNetwork.isBiconnectedComponent_iff_isBlob`, with `Graph.IsBlob`).
* The source uses level-2 networks without defining them; its proof of Theorem 6.5 (p. 19) treats
  biconnected components with one or two reticulation arcs. `HGTNetwork.IsLevelTwo` asks every
  biconnected component to contain at most two transfer arcs.
* Leaf-grafts and minimal support networks are relations between networks: the source builds
  them by gluing and by adding leaves, which is recorded by maps between vertices and arcs.

## References

* [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks*][hendriksen2019treemetrizable]
-/

public section

open Graph

namespace Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks

open Domains.Biology.Phylogenetics.TreeOfBlobs

/-- **HGT network.** An HGT network on a taxon set $X$ is a rooted binary phylogenetic network on
$X$, that is, a finite acyclic directed multigraph with a root of in-degree $0$ and out-degree $2$,
leaves of in-degree $1$ and out-degree $0$ labelled bijectively by $X$, and every other vertex
either a tree vertex, of in-degree $1$ and out-degree $2$, or a reticulation vertex, of in-degree
$2$ and out-degree $1$, together with a set of transfer arcs, the other arcs being tree arcs, such
that

* every transfer arc ends at a reticulation vertex, and every reticulation vertex is the head of
  exactly one transfer arc;
* every vertex other than the root and the leaves is the tail of at least one tree arc;
* some function $t$ from the vertices to $\mathbb{R}$ has $t(u) < t(v)$ for every tree arc from
  $u$ to $v$ and $t(u) = t(v)$ for every transfer arc from $u$ to $v$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 2.3,
p. 4)][hendriksen2019treemetrizable]. -/
structure HGTNetwork (X V E : Type*) [Finite V] [Finite E] extends RootedBinaryNetwork X V E where
  /-- The transfer arcs, also called reticulation arcs; the other arcs are the tree arcs. -/
  IsTransfer : E → Prop
  /-- A transfer arc ends at a reticulation vertex, a vertex of in-degree $2$. -/
  card_tgt_of_isTransfer : ∀ e, IsTransfer e → Nat.card {f // tgt f = tgt e} = 2
  /-- A reticulation vertex is the head of exactly one transfer arc. -/
  existsUnique_isTransfer : ∀ v, Nat.card {f // tgt f = v} = 2 → ∃! e, tgt e = v ∧ IsTransfer e
  /-- Every vertex other than the root and the leaves is the tail of a tree arc. -/
  exists_tree_arc : ∀ v, v ≠ root → v ∉ Set.range leaf → ∃ e, src e = v ∧ ¬ IsTransfer e
  /-- A time function: it increases along tree arcs and takes equal values at the two ends of a
  transfer arc. -/
  exists_time : ∃ t : V → ℝ, ∀ e, (IsTransfer e → t (src e) = t (tgt e)) ∧
    (¬ IsTransfer e → t (src e) < t (tgt e))

/-- **Child cluster.** For a family $\mathcal C$ of sets of taxa, a set $D$ is a child cluster of a
set $C$ when both lie in $\mathcal C$, $D$ is a proper subset of $C$ and no member of $\mathcal C$
is both a proper superset of $D$ and a proper subset of $C$.

Source: derived here. -/
def IsChildCluster {X : Type*} (𝒞 : Set (Set X)) (C D : Set X) : Prop :=
  ∃ (hC : C ∈ 𝒞) (hD : D ∈ 𝒞), (⟨D, hD⟩ : 𝒞) ⋖ ⟨C, hC⟩

-- Unfolds `IsChildCluster`.
theorem isChildCluster_iff {X : Type*} {𝒞 : Set (Set X)} {C D : Set X} :
    IsChildCluster 𝒞 C D ↔ ∃ (hC : C ∈ 𝒞) (hD : D ∈ 𝒞), (⟨D, hD⟩ : 𝒞) ⋖ ⟨C, hC⟩ :=
  Iff.rfl

section Bridges

variable {α β : Type*} {G : Graph α β} {e f : β}

-- Deleting a cut edge `f` creates no new cut edge: an edge `e ≠ f` that is not a cut edge of `G`
-- is not one of `G` without `f`. If `{e}` were an edge cut of `G` without `f`, then `{e}` or
-- `{e, f}` would be an edge cut of `G`, and in the second case its symmetric difference with the
-- cut `{f}` would be the cut `{e}`.
private theorem not_isBridge_deleteEdges_singleton (hf : G.IsBridge f) (hef : e ≠ f)
    (he : ¬ G.IsBridge e) : ¬ (G.deleteEdges {f}).IsBridge e := by
  intro hb
  obtain ⟨S, hS⟩ := isBridge_iff_exists_edgeCut_eq.1 hb
  obtain ⟨T, hT⟩ := isBridge_iff_exists_edgeCut_eq.1 hf
  -- the edges of `G` other than `f` that cross `S` are those of `G` without `f`: only `e`
  have hcut : ∀ g, g ≠ f → (g ∈ G.edgeCut S ↔ g = e) := by
    intro g hgf
    have h := Set.ext_iff.1 hS g
    rw [IsSubgraph.edgeCut_eq_inter deleteEdges_le, Set.mem_singleton_iff] at h
    rw [← h]
    exact ⟨fun hg ↦ ⟨⟨edgeCut_subset_edgeSet hg, hgf⟩, hg⟩, fun hg ↦ hg.2⟩
  by_cases hfS : f ∈ G.edgeCut S
  · refine he (isBridge_iff_exists_edgeCut_eq.2 ⟨symmDiff S T, ?_⟩)
    rw [edgeCut_symmDiff, hT]
    ext g
    simp only [Set.mem_symmDiff, Set.mem_singleton_iff]
    by_cases hgf : g = f
    · subst hgf
      simp [hfS, Ne.symm hef]
    · rw [hcut g hgf]
      tauto
  · refine he (isBridge_iff_exists_edgeCut_eq.2 ⟨S, ?_⟩)
    ext g
    rw [Set.mem_singleton_iff]
    by_cases hgf : g = f
    · subst hgf
      exact ⟨fun h ↦ absurd h hfS, fun h ↦ absurd h.symm hef⟩
    · exact hcut g hgf

-- Deleting finitely many cut edges creates no new cut edge.
private theorem not_isBridge_deleteEdges_of_finite {F : Set β} (hF : F.Finite)
    (hFb : ∀ g ∈ F, G.IsBridge g) (he : ¬ G.IsBridge e) : ¬ (G.deleteEdges F).IsBridge e := by
  induction F, hF using Set.Finite.induction_on with
  | empty => rwa [deleteEdges_empty]
  | @insert f F hfF hF ih =>
    have hf : G.IsBridge f := hFb f (Set.mem_insert f F)
    have ih := ih fun g hg ↦ hFb g (Set.mem_insert_of_mem f hg)
    rw [Set.insert_eq, Set.union_comm, ← deleteEdges_deleteEdges]
    refine not_isBridge_deleteEdges_singleton (hf.anti_of_mem deleteEdges_le ?_) ?_ ih
    · exact ⟨hf.mem_edgeSet, hfF⟩
    · rintro rfl
      exact he hf

end Bridges

namespace HGTNetwork

variable {X V E : Type*} [Finite V] [Finite E] (N : HGTNetwork X V E)

-- No two arcs of an HGT network have the same tail and the same head.
theorem eq_of_src_eq_of_tgt_eq {e f : E} (hs : N.src e = N.src f) (ht : N.tgt e = N.tgt f) :
    e = f := by
  obtain ⟨t, htime⟩ := N.exists_time
  by_contra hef
  by_cases he : N.IsTransfer e <;> by_cases hf : N.IsTransfer f
  · obtain ⟨g, -, hg⟩ := N.existsUnique_isTransfer (N.tgt e) (N.card_tgt_of_isTransfer e he)
    exact hef ((hg e ⟨rfl, he⟩).trans (hg f ⟨ht.symm, hf⟩).symm)
  · have h1 := (htime e).1 he
    have h2 := (htime f).2 hf
    rw [hs, ht] at h1
    linarith
  · have h1 := (htime f).1 hf
    have h2 := (htime e).2 he
    rw [← hs, ← ht] at h1
    linarith
  · have h2 : Nat.card {g // N.tgt g = N.tgt e} = 2 := by
      have hle := N.toRootedBinaryNetwork.indeg_le_two (N.tgt e)
      have : Nontrivial {g // N.tgt g = N.tgt e} :=
        ⟨⟨e, rfl⟩, ⟨f, ht.symm⟩, fun h ↦ hef (congrArg Subtype.val h)⟩
      have := Finite.one_lt_card (α := {g // N.tgt g = N.tgt e})
      omega
    obtain ⟨g, ⟨hgt, hg⟩, -⟩ := N.existsUnique_isTransfer (N.tgt e) h2
    have hne : ∀ a (ha : N.tgt a = N.tgt e), ¬ N.IsTransfer a →
        (⟨a, ha⟩ : {g // N.tgt g = N.tgt e}) ≠ ⟨g, hgt⟩ := fun a ha hna h ↦
      hna (by rw [show a = g from congrArg Subtype.val h]; exact hg)
    exact hef (congrArg Subtype.val
      (((Nat.card_eq_two_iff' _).1 h2).unique (hne e rfl he) (hne f ht.symm hf)))

/-- **Tree arcs of an HGT network.** The tree arcs of an HGT network $N$ are its arcs that are not
transfer arcs.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 2.3,
p. 4)][hendriksen2019treemetrizable]. -/
def treeArcs : Set E := {e | ¬ N.IsTransfer e}

-- Unfolds `HGTNetwork.treeArcs`.
theorem mem_treeArcs {e : E} : e ∈ N.treeArcs ↔ ¬ N.IsTransfer e :=
  Iff.rfl

/-- **Admissible arc lengths and reticulation probabilities.** For an HGT network $N$, two real
functions $w$ and $\alpha$ on its arcs are admissible when $w(e) > 0$ for every tree arc $e$,
$0 < \alpha(e) < 1$ for every arc $e$ into a reticulation vertex, and $\alpha(e) + \alpha(f) = 1$
for the two arcs $e \ne f$ into each reticulation vertex. Only these values of $w$ and $\alpha$
are constrained.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Section 2.3,
pp. 5–6)][hendriksen2019treemetrizable]. -/
def IsAdmissible (w α : E → ℝ) : Prop :=
  (∀ e, ¬ N.IsTransfer e → 0 < w e) ∧ (∀ e, N.IsHybridEdge e → 0 < α e ∧ α e < 1) ∧
    ∀ e f, N.IsHybridEdge e → e ≠ f → N.tgt e = N.tgt f → α e + α f = 1

-- Unfolds `HGTNetwork.IsAdmissible`.
theorem isAdmissible_iff {w α : E → ℝ} :
    N.IsAdmissible w α ↔ (∀ e, ¬ N.IsTransfer e → 0 < w e) ∧
      (∀ e, N.IsHybridEdge e → 0 < α e ∧ α e < 1) ∧
      ∀ e f, N.IsHybridEdge e → e ≠ f → N.tgt e = N.tgt f → α e + α f = 1 :=
  Iff.rfl

/-- **Choice of parents in an HGT network.** A set $K$ of arcs of an HGT network $N$ is a choice of
parents when every vertex of $N$ other than the root is the head of exactly one arc of $K$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Section 2.2,
p. 4)][hendriksen2019treemetrizable]. -/
def IsChoice (K : Set E) : Prop :=
  ∀ v, v ≠ N.root → ∃! e, e ∈ K ∧ N.tgt e = v

-- Unfolds `HGTNetwork.IsChoice`.
theorem isChoice_iff {K : Set E} :
    N.IsChoice K ↔ ∀ v, v ≠ N.root → ∃! e, e ∈ K ∧ N.tgt e = v :=
  Iff.rfl

-- The tree arcs form a choice of parents: every vertex other than the root is the head of exactly
-- one tree arc.
theorem isChoice_treeArcs : N.IsChoice N.treeArcs := by
  intro v hv
  rcases N.degree_cases v hv with h | h | h
  all_goals try
    obtain ⟨hsub, ⟨⟨e, he⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 h.1
    refine ⟨e, ⟨fun hT ↦ ?_, he⟩, fun f hf ↦ congrArg Subtype.val (hsub.elim ⟨f, hf.2⟩ ⟨e, he⟩)⟩
    have := N.card_tgt_of_isTransfer e hT
    rw [he, h.1] at this
    omega
  obtain ⟨g, ⟨hgt, hg⟩, hguniq⟩ := N.existsUnique_isTransfer v h.1
  obtain ⟨⟨f, hft⟩, hfg, -⟩ := (Nat.card_eq_two_iff' (⟨g, hgt⟩ : {g // N.tgt g = v})).1 h.1
  have hfT : ¬ N.IsTransfer f := fun hT ↦ hfg (Subtype.ext (hguniq f ⟨hft, hT⟩))
  refine ⟨f, ⟨hfT, hft⟩, fun a ha ↦ ?_⟩
  have hag : (⟨a, ha.2⟩ : {g // N.tgt g = v}) ≠ ⟨g, hgt⟩ := fun h' ↦
    ha.1 (by rw [show a = g from congrArg Subtype.val h']; exact hg)
  exact congrArg Subtype.val
    (((Nat.card_eq_two_iff' _).1 h.1).unique hag hfg)

/-- **Descent along a set of arcs.** For an HGT network $N$, a set $K$ of its arcs and two vertices
$u$ and $v$, the vertex $v$ descends from $u$ along $K$ when some directed path from $u$ to $v$,
possibly of length zero, uses only arcs in $K$.

Source: derived here. -/
def Descends (K : Set E) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ∃ e ∈ K, N.src e = a ∧ N.tgt e = b) u v

-- Unfolds `HGTNetwork.Descends`.
theorem descends_iff {K : Set E} {u v : V} :
    N.Descends K u v ↔
      Relation.ReflTransGen (fun a b ↦ ∃ e ∈ K, N.src e = a ∧ N.tgt e = b) u v :=
  Iff.rfl

/-- **Arcs above a vertex along a set of arcs.** For an HGT network $N$, a set $K$ of its arcs and
a vertex $v$, the arcs $e \in K$ such that $v$ descends along $K$ from the head of $e$.

Source: derived here. -/
def pathArcs (K : Set E) (v : V) : Set E :=
  {e | e ∈ K ∧ N.Descends K (N.tgt e) v}

-- Unfolds `HGTNetwork.pathArcs`.
theorem mem_pathArcs {K : Set E} {v : V} {e : E} :
    e ∈ N.pathArcs K v ↔ e ∈ K ∧ N.Descends K (N.tgt e) v :=
  Iff.rfl

/-- **Distance between two leaves along a set of arcs.** For an HGT network $N$ on $X$, a set $K$
of its arcs, a real function $w$ on its arcs and two taxa $x, y \in X$, the sum of $w(e)$ over the
tree arcs $e \in K$ such that exactly one of the leaves $x$ and $y$ descends along $K$ from the
head of $e$.

Source: introduced here, for the distance between two leaves in a weighted displayed tree of
[M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Section 2.1, p. 3, and
Section 2.3, pp. 5–6)][hendriksen2019treemetrizable], which is defined there for the tree kept when
one of the two arcs into each reticulation vertex is chosen, with positive lengths on its tree arcs.
-/
noncomputable def displayedDist (K : Set E) (w : E → ℝ) (x y : X) : ℝ :=
  ∑ᶠ e ∈ symmDiff (N.pathArcs K (N.leaf x)) (N.pathArcs K (N.leaf y)), N.treeArcs.indicator w e

-- Unfolds `HGTNetwork.displayedDist`.
theorem displayedDist_def (K : Set E) (w : E → ℝ) (x y : X) :
    N.displayedDist K w x y =
      ∑ᶠ e ∈ symmDiff (N.pathArcs K (N.leaf x)) (N.pathArcs K (N.leaf y)),
        N.treeArcs.indicator w e := by
  rw [displayedDist]

/-- **Weight of a choice of parents.** For an HGT network $N$, a real function $\alpha$ on its arcs
and a set $K$ of its arcs, the product of $\alpha(e)$ over the arcs $e \in K$ that end at a
reticulation vertex.

Source: introduced here, for the probability of a choice of parents in [M. Hendriksen and
A. Francis, *Tree-metrizable HGT networks* (Section 2.3, equation (1),
p. 6)][hendriksen2019treemetrizable], which is defined there for a choice of one of the two arcs
into each reticulation vertex, with reticulation probabilities $\alpha$ in $(0, 1)$ such that
$\alpha(a) + \alpha(a') = 1$ for the two arcs $a, a'$ into each reticulation vertex. -/
noncomputable def choiceWeight (α : E → ℝ) (K : Set E) : ℝ :=
  ∏ᶠ e ∈ K ∩ {e | N.IsHybridEdge e}, α e

-- Unfolds `HGTNetwork.choiceWeight`.
theorem choiceWeight_def (α : E → ℝ) (K : Set E) :
    N.choiceWeight α K = ∏ᶠ e ∈ K ∩ {e | N.IsHybridEdge e}, α e := by
  rw [choiceWeight]

/-- **Weighted distance of an HGT network.** For an HGT network $N$ on $X$, real functions $w$ and
$\alpha$ on its arcs and two taxa $x, y \in X$, the sum, over all choices of parents $K$ of $N$, of
the product of $\alpha(e)$ over the arcs $e \in K$ that end at a reticulation vertex, times the sum
of $w(e)$ over the tree arcs $e \in K$ such that exactly one of the leaves $x$ and $y$ descends
along $K$ from the head of $e$.

Source: introduced here, for the distance of a weighted HGT network in [M. Hendriksen and
A. Francis, *Tree-metrizable HGT networks* (Section 2.3, equations (1) and (2),
p. 6)][hendriksen2019treemetrizable], which is defined there for positive lengths $w$ on the tree
arcs and reticulation probabilities $\alpha$ in $(0, 1)$ such that $\alpha(a) + \alpha(a') = 1$
for the two arcs $a, a'$ into each reticulation vertex. -/
noncomputable def networkDist (w α : E → ℝ) (x y : X) : ℝ :=
  ∑ᶠ K ∈ {K : Set E | N.IsChoice K}, N.choiceWeight α K * N.displayedDist K w x y

-- Unfolds `HGTNetwork.networkDist`.
theorem networkDist_def (w α : E → ℝ) (x y : X) :
    N.networkDist w α x y =
      ∑ᶠ K ∈ {K : Set E | N.IsChoice K}, N.choiceWeight α K * N.displayedDist K w x y := by
  rw [networkDist]

/-- **Trees among HGT networks.** An HGT network is a tree when it has no transfer arcs.

Source: introduced here, for the rooted binary phylogenetic trees of [M. Hendriksen and
A. Francis, *Tree-metrizable HGT networks* (Definition 2.1, p. 3)][hendriksen2019treemetrizable]. -/
def IsTree : Prop := ∀ e, ¬ N.IsTransfer e

-- Unfolds `HGTNetwork.IsTree`.
theorem isTree_iff : N.IsTree ↔ ∀ e, ¬ N.IsTransfer e :=
  Iff.rfl

-- A tree keeps all its arcs: the set of all arcs is a choice of parents.
theorem IsTree.isChoice_univ (hN : N.IsTree) : N.IsChoice Set.univ := by
  have h : N.treeArcs = Set.univ := Set.eq_univ_of_forall hN
  rw [← h]
  exact N.isChoice_treeArcs

/-- **$T$-metrizable HGT network.** For an HGT network $N$ on $X$ and an HGT network $T$ on $X$, the
network $N$ is $T$-metrizable when $T$ has no transfer arcs and, for some admissible arc lengths
$w$ and reticulation probabilities $\alpha$ on $N$ and some positive lengths $w'$ on the arcs of
$T$, the weighted distance of $N$ for $w$ and $\alpha$ between any two taxa $x, y \in X$ equals the
sum of $w'(f)$ over the arcs $f$ of $T$ from whose head exactly one of the leaves $x$ and $y$
descends.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 2.5,
p. 7)][hendriksen2019treemetrizable], where trees are rooted binary phylogenetic trees (Section 2.1,
p. 3). -/
def IsMetrizableOn {W F : Type*} [Finite W] [Finite F] (T : HGTNetwork X W F) : Prop :=
  T.IsTree ∧ ∃ w α, N.IsAdmissible w α ∧ ∃ w' : F → ℝ, (∀ f, 0 < w' f) ∧
    ∀ x y, N.networkDist w α x y = T.displayedDist Set.univ w' x y

-- Unfolds `HGTNetwork.IsMetrizableOn`.
theorem isMetrizableOn_iff {W F : Type*} [Finite W] [Finite F] (T : HGTNetwork X W F) :
    N.IsMetrizableOn T ↔ T.IsTree ∧ ∃ w α, N.IsAdmissible w α ∧ ∃ w' : F → ℝ, (∀ f, 0 < w' f) ∧
      ∀ x y, N.networkDist w α x y = T.displayedDist Set.univ w' x y :=
  Iff.rfl

/-- **Tree-metrizable HGT network.** An HGT network $N$ on $X$ is tree-metrizable when it is
$T$-metrizable for some HGT network $T$ on $X$ without transfer arcs.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 2.5,
p. 7)][hendriksen2019treemetrizable], where trees are rooted binary phylogenetic trees (Section 2.1,
p. 3). -/
def IsTreeMetrizable : Prop :=
  ∃ (W F : Type) (_ : Finite W) (_ : Finite F) (T : HGTNetwork X W F), N.IsMetrizableOn T

-- Unfolds `HGTNetwork.IsTreeMetrizable`.
theorem isTreeMetrizable_iff :
    N.IsTreeMetrizable ↔
      ∃ (W F : Type) (_ : Finite W) (_ : Finite F) (T : HGTNetwork X W F), N.IsMetrizableOn T :=
  Iff.rfl

/-- **Cluster of a vertex along a set of arcs.** For an HGT network $N$ on $X$, a set $K$ of its
arcs and a vertex $v$, the set of taxa $x \in X$ whose leaf descends from $v$ along $K$.

Source: derived here. -/
def cluster (K : Set E) (v : V) : Set X :=
  {x | N.Descends K v (N.leaf x)}

-- Unfolds `HGTNetwork.cluster`.
theorem mem_cluster {K : Set E} {v : V} {x : X} :
    x ∈ N.cluster K v ↔ N.Descends K v (N.leaf x) :=
  Iff.rfl

/-- **Clusters along a set of arcs.** For an HGT network $N$ on $X$ and a set $K$ of its arcs, the
nonempty sets of taxa that are, for some vertex $v$, the set of taxa whose leaf descends from $v$
along $K$.

Source: derived here. -/
def clusters (K : Set E) : Set (Set X) :=
  {C | C.Nonempty ∧ ∃ v, N.cluster K v = C}

-- Unfolds `HGTNetwork.clusters`.
theorem mem_clusters {K : Set E} {C : Set X} :
    C ∈ N.clusters K ↔ C.Nonempty ∧ ∃ v, N.cluster K v = C :=
  Iff.rfl

/-- **Splits along a set of arcs.** For an HGT network $N$ on $X$ and a set $K$ of its arcs, the
sets of taxa that are a cluster along $K$ or the complement in $X$ of one.

Source: derived here. -/
def splits (K : Set E) : Set (Set X) :=
  {A | ∃ C ∈ N.clusters K, A = C ∨ A = Cᶜ}

-- Unfolds `HGTNetwork.splits`.
theorem mem_splits {K : Set E} {A : Set X} :
    A ∈ N.splits K ↔ ∃ C ∈ N.clusters K, A = C ∨ A = Cᶜ :=
  Iff.rfl

/-- **Displayed tree.** An HGT network $N$ on $X$ displays an HGT network $T$ on $X$ when $T$ has no
transfer arcs and, for some choice of parents $K$ of $N$, the clusters along $K$ are the clusters
along all arcs of $T$: for every nonempty set $C$ of taxa, $C$ is the set of taxa whose leaf
descends along $K$ from some vertex of $N$ exactly when $C$ is the set of taxa whose leaf descends
from some vertex of $T$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Section 2.2,
p. 4)][hendriksen2019treemetrizable]. -/
def Displays {W F : Type*} [Finite W] [Finite F] (T : HGTNetwork X W F) : Prop :=
  T.IsTree ∧ ∃ K, N.IsChoice K ∧ N.clusters K = T.clusters Set.univ

-- Unfolds `HGTNetwork.Displays`.
theorem displays_iff {W F : Type*} [Finite W] [Finite F] (T : HGTNetwork X W F) :
    N.Displays T ↔ T.IsTree ∧ ∃ K, N.IsChoice K ∧ N.clusters K = T.clusters Set.univ :=
  Iff.rfl

-- In a tree, no vertex is the head of two arcs.
variable {N} in
theorem IsTree.not_isHybridEdge (hN : N.IsTree) (e : E) : ¬ N.IsHybridEdge e := fun h ↦ by
  obtain ⟨g, ⟨-, hg⟩, -⟩ := N.existsUnique_isTransfer (N.tgt e) h
  exact hN g hg

-- A tree has a single choice of parents: the set of all of its arcs.
variable {N} in
theorem IsTree.isChoice_iff_eq_univ (hN : N.IsTree) {K : Set E} :
    N.IsChoice K ↔ K = Set.univ := by
  refine ⟨fun hK ↦ Set.eq_univ_of_forall fun e ↦ ?_, fun h ↦ h ▸ hN.isChoice_univ⟩
  have hne : N.tgt e ≠ N.root := fun h ↦
    N.toRootedBinaryNetwork.not_transGen_root (N.src e) (.single ⟨e, rfl, h⟩)
  obtain ⟨f, ⟨hfK, hft⟩, -⟩ := hK (N.tgt e) hne
  have h1 : Nat.card {g // N.tgt g = N.tgt e} = 1 := by
    rcases N.degree_cases (N.tgt e) hne with h | h | h
    · exact h.1
    · exact h.1
    · exact absurd h.1 (hN.not_isHybridEdge e)
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h1
  rwa [show e = f from congrArg Subtype.val (hsub.elim ⟨e, rfl⟩ ⟨f, hft⟩)]

-- A tree displays itself.
variable {N} in
theorem IsTree.displays_self (hN : N.IsTree) : N.Displays N :=
  ⟨hN, Set.univ, hN.isChoice_univ, rfl⟩

-- A tree is metrizable on itself.
variable {N} in
theorem IsTree.isMetrizableOn_self (hN : N.IsTree) : N.IsMetrizableOn N := by
  have hK : {K : Set E | N.IsChoice K} = {Set.univ} :=
    Set.ext fun _ ↦ hN.isChoice_iff_eq_univ
  have hT : N.treeArcs = Set.univ := Set.eq_univ_of_forall hN
  refine ⟨hN, fun _ ↦ 1, fun _ ↦ 1,
    ⟨fun _ _ ↦ one_pos, fun e he ↦ absurd he (hN.not_isHybridEdge e),
      fun e _ he ↦ absurd he (hN.not_isHybridEdge e)⟩, fun _ ↦ 1, fun _ ↦ one_pos, fun x y ↦ ?_⟩
  rw [networkDist_def, hK, finsum_mem_singleton, choiceWeight_def, finprod_mem_one, one_mul]

/-- **Adjacent arcs of the underlying tree.** For an HGT network $N$ on $X$, write $\mathcal C$ for
the clusters along its tree arcs. Two sets of taxa $C$ and $D$ are adjacent arcs of the underlying
tree of $N$ when $D$ is a child cluster of $C$ in $\mathcal C$, or $C$ is a child cluster of $D$,
or both are child clusters of a common member of $\mathcal C$, or $C$ is a child cluster of $X$ and
$D$ is a child cluster of $X \setminus C$, or $D$ is a child cluster of $X$ and $C$ is a child
cluster of $X \setminus D$.

Source: introduced here, for the adjacency of arcs of the underlying tree in
[M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (p. 7)][hendriksen2019treemetrizable],
which is read there in the unrooted tree obtained by suppressing the root. -/
def AdjacentArcs (C D : Set X) : Prop :=
  IsChildCluster (N.clusters N.treeArcs) C D ∨ IsChildCluster (N.clusters N.treeArcs) D C ∨
    (∃ P, IsChildCluster (N.clusters N.treeArcs) P C ∧ IsChildCluster (N.clusters N.treeArcs) P D) ∨
    (IsChildCluster (N.clusters N.treeArcs) Set.univ C ∧
      IsChildCluster (N.clusters N.treeArcs) Cᶜ D) ∨
    (IsChildCluster (N.clusters N.treeArcs) Set.univ D ∧
      IsChildCluster (N.clusters N.treeArcs) Dᶜ C)

-- Unfolds `HGTNetwork.AdjacentArcs`.
theorem adjacentArcs_iff {C D : Set X} :
    N.AdjacentArcs C D ↔
      IsChildCluster (N.clusters N.treeArcs) C D ∨ IsChildCluster (N.clusters N.treeArcs) D C ∨
        (∃ P, IsChildCluster (N.clusters N.treeArcs) P C ∧
          IsChildCluster (N.clusters N.treeArcs) P D) ∨
        (IsChildCluster (N.clusters N.treeArcs) Set.univ C ∧
          IsChildCluster (N.clusters N.treeArcs) Cᶜ D) ∨
        (IsChildCluster (N.clusters N.treeArcs) Set.univ D ∧
          IsChildCluster (N.clusters N.treeArcs) Dᶜ C) :=
  Iff.rfl

/-- **Non-trivial transfer arc.** A transfer arc $e$ of an HGT network $N$ is non-trivial when the
set of taxa whose leaf descends along tree arcs from the tail of $e$ and the set of taxa whose leaf
descends along tree arcs from the head of $e$ are not adjacent arcs of the underlying tree of $N$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 2.7,
p. 7)][hendriksen2019treemetrizable]. -/
def IsNontrivialTransfer (e : E) : Prop :=
  N.IsTransfer e ∧
    ¬ N.AdjacentArcs (N.cluster N.treeArcs (N.src e)) (N.cluster N.treeArcs (N.tgt e))

-- Unfolds `HGTNetwork.IsNontrivialTransfer`.
theorem isNontrivialTransfer_iff {e : E} :
    N.IsNontrivialTransfer e ↔ N.IsTransfer e ∧
      ¬ N.AdjacentArcs (N.cluster N.treeArcs (N.src e)) (N.cluster N.treeArcs (N.tgt e)) :=
  Iff.rfl

/-- **Number of non-trivial transfer arcs.** The number of non-trivial transfer arcs of an HGT
network $N$: transfer arcs $e$ such that the sets of taxa whose leaf descends along tree arcs from
the tail and from the head of $e$ are not adjacent arcs of the underlying tree of $N$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 2.7,
p. 7)][hendriksen2019treemetrizable]. -/
noncomputable def nontrivialCount : ℕ := Nat.card {e // N.IsNontrivialTransfer e}

-- Unfolds `HGTNetwork.nontrivialCount`.
theorem nontrivialCount_def : N.nontrivialCount = Nat.card {e // N.IsNontrivialTransfer e} := by
  rw [nontrivialCount]

/-- **HGT-connected arcs.** Two sets of taxa $C$ and $D$ are HGT-connected in an HGT network $N$
when some transfer arc $e$ of $N$ has $C$ and $D$, in either order, as the set of taxa whose leaf
descends along tree arcs from the tail of $e$ and the set of taxa whose leaf descends along tree
arcs from the head of $e$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 6.1,
p. 17)][hendriksen2019treemetrizable]. -/
def HGTConnected (C D : Set X) : Prop :=
  ∃ e, N.IsTransfer e ∧
    (N.cluster N.treeArcs (N.src e) = C ∧ N.cluster N.treeArcs (N.tgt e) = D ∨
      N.cluster N.treeArcs (N.src e) = D ∧ N.cluster N.treeArcs (N.tgt e) = C)

-- Unfolds `HGTNetwork.HGTConnected`.
theorem hgtConnected_iff {C D : Set X} :
    N.HGTConnected C D ↔ ∃ e, N.IsTransfer e ∧
      (N.cluster N.treeArcs (N.src e) = C ∧ N.cluster N.treeArcs (N.tgt e) = D ∨
        N.cluster N.treeArcs (N.src e) = D ∧ N.cluster N.treeArcs (N.tgt e) = C) :=
  Iff.rfl

/-- **Leaf-graft.** For HGT networks $N$ on $X$ and $N_1$ on $Y$ and a taxon $\ell \in X$, an HGT
network $N'$ on the disjoint union of $X \setminus \{\ell\}$ and $Y$ is a leaf-graft of $N_1$ onto
$N$ at $\ell$ when it is obtained from disjoint copies of $N$ and $N_1$ by identifying the root of
$N_1$ with the leaf $\ell$ of $N$: injective maps send the vertices of $N$ and of $N_1$ onto the
vertices of $N'$, meeting only at the image of the leaf $\ell$, which is also the image of the root
of $N_1$; injective maps send the arcs of $N$ and of $N_1$ onto the arcs of $N'$ with disjoint
images, preserving tails, heads and transfer arcs; and each taxon labels the image of its leaf.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 4.1,
p. 9)][hendriksen2019treemetrizable]. -/
def IsLeafGraft {Y W F V' E' : Type*} [Finite W] [Finite F] [Finite V'] [Finite E']
    (N₁ : HGTNetwork Y W F) (ℓ : X) (N' : HGTNetwork ({x // x ≠ ℓ} ⊕ Y) V' E') : Prop :=
  ∃ (φ : V → V') (ψ : W → V') (φE : E → E') (ψE : F → E'),
    Function.Injective φ ∧ Function.Injective ψ ∧ φ (N.leaf ℓ) = ψ N₁.root ∧
    (∀ v u, φ v = ψ u → v = N.leaf ℓ) ∧ (∀ v', v' ∈ Set.range φ ∨ v' ∈ Set.range ψ) ∧
    Function.Injective φE ∧ Function.Injective ψE ∧ (∀ e f, φE e ≠ ψE f) ∧
    (∀ e', e' ∈ Set.range φE ∨ e' ∈ Set.range ψE) ∧
    (∀ e, N'.src (φE e) = φ (N.src e) ∧ N'.tgt (φE e) = φ (N.tgt e) ∧
      (N'.IsTransfer (φE e) ↔ N.IsTransfer e)) ∧
    (∀ f, N'.src (ψE f) = ψ (N₁.src f) ∧ N'.tgt (ψE f) = ψ (N₁.tgt f) ∧
      (N'.IsTransfer (ψE f) ↔ N₁.IsTransfer f)) ∧
    (∀ x : {x // x ≠ ℓ}, N'.leaf (.inl x) = φ (N.leaf x)) ∧ ∀ y, N'.leaf (.inr y) = ψ (N₁.leaf y)

-- Unfolds `HGTNetwork.IsLeafGraft`.
theorem isLeafGraft_iff {Y W F V' E' : Type*} [Finite W] [Finite F] [Finite V'] [Finite E']
    (N₁ : HGTNetwork Y W F) (ℓ : X) (N' : HGTNetwork ({x // x ≠ ℓ} ⊕ Y) V' E') :
    N.IsLeafGraft N₁ ℓ N' ↔ ∃ (φ : V → V') (ψ : W → V') (φE : E → E') (ψE : F → E'),
      Function.Injective φ ∧ Function.Injective ψ ∧ φ (N.leaf ℓ) = ψ N₁.root ∧
      (∀ v u, φ v = ψ u → v = N.leaf ℓ) ∧ (∀ v', v' ∈ Set.range φ ∨ v' ∈ Set.range ψ) ∧
      Function.Injective φE ∧ Function.Injective ψE ∧ (∀ e f, φE e ≠ ψE f) ∧
      (∀ e', e' ∈ Set.range φE ∨ e' ∈ Set.range ψE) ∧
      (∀ e, N'.src (φE e) = φ (N.src e) ∧ N'.tgt (φE e) = φ (N.tgt e) ∧
        (N'.IsTransfer (φE e) ↔ N.IsTransfer e)) ∧
      (∀ f, N'.src (ψE f) = ψ (N₁.src f) ∧ N'.tgt (ψE f) = ψ (N₁.tgt f) ∧
        (N'.IsTransfer (ψE f) ↔ N₁.IsTransfer f)) ∧
      (∀ x : {x // x ≠ ℓ}, N'.leaf (.inl x) = φ (N.leaf x)) ∧
      ∀ y, N'.leaf (.inr y) = ψ (N₁.leaf y) :=
  Iff.rfl

/-- **Caterpillar network.** Write the taxa $0, 1, \dots, n - 1$ as $x_1, x_2, \dots, x_n$. An HGT
network $N$ on these taxa is a caterpillar network when $n > 3$ and

* the clusters along its tree arcs are the singletons and the sets $\{x_1, \dots, x_k\}$ for
  $2 \le k \le n$;
* its transfer arcs are $n - 2$ distinct arcs $a_1, \dots, a_{n-2}$, where only the leaf $x_i$
  descends along tree arcs from the tail of $a_i$ and only the leaf $x_n$ descends along tree arcs
  from the head of $a_i$;
* for $i < j$, the head of $a_i$ descends along tree arcs from the head of $a_j$.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 5.2,
p. 11)][hendriksen2019treemetrizable]. -/
def IsCaterpillarNetwork {n : ℕ} (N : HGTNetwork (Fin n) V E) : Prop :=
  3 < n ∧
    N.clusters N.treeArcs =
      {C | (∃ k : ℕ, 1 ≤ k ∧ k < n ∧ C = {x | x.val ≤ k}) ∨ ∃ i, C = {i}} ∧
    ∃ a : Fin (n - 2) → E, Function.Injective a ∧ (∀ e, N.IsTransfer e ↔ e ∈ Set.range a) ∧
      (∀ i, N.cluster N.treeArcs (N.src (a i)) = {x | x.val = i.val} ∧
        N.cluster N.treeArcs (N.tgt (a i)) = {x | x.val = n - 1}) ∧
      ∀ i j, i < j → N.Descends N.treeArcs (N.tgt (a j)) (N.tgt (a i))

-- Unfolds `HGTNetwork.IsCaterpillarNetwork`.
theorem isCaterpillarNetwork_iff {n : ℕ} (N : HGTNetwork (Fin n) V E) :
    N.IsCaterpillarNetwork ↔ 3 < n ∧
      N.clusters N.treeArcs =
        {C | (∃ k : ℕ, 1 ≤ k ∧ k < n ∧ C = {x | x.val ≤ k}) ∨ ∃ i, C = {i}} ∧
      ∃ a : Fin (n - 2) → E, Function.Injective a ∧ (∀ e, N.IsTransfer e ↔ e ∈ Set.range a) ∧
        (∀ i, N.cluster N.treeArcs (N.src (a i)) = {x | x.val = i.val} ∧
          N.cluster N.treeArcs (N.tgt (a i)) = {x | x.val = n - 1}) ∧
        ∀ i j, i < j → N.Descends N.treeArcs (N.tgt (a j)) (N.tgt (a i)) :=
  Iff.rfl

/-- **Height of a tree.** For an HGT network $T$ on $X$, the largest, over the taxa $x \in X$, of
the number of vertices from which the leaf $x$ can be reached along a directed path of positive
length.

Source: introduced here, for the height of trees in [M. Hendriksen and A. Francis,
*Tree-metrizable HGT networks* (Corollary 5.5, p. 16)][hendriksen2019treemetrizable]. -/
noncomputable def height : ℕ :=
  ⨆ x : X, Nat.card {u // Relation.TransGen N.toDigraph.Adj u (N.leaf x)}

-- Unfolds `HGTNetwork.height`.
theorem height_def :
    N.height = ⨆ x : X, Nat.card {u // Relation.TransGen N.toDigraph.Adj u (N.leaf x)} := by
  rw [height]

/-- **Biconnected component.** A biconnected component of an HGT network $N$ is a maximal connected
subgraph $B$ of its underlying undirected multigraph that stays connected after the removal of any
one of its arcs.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 6.3,
p. 18)][hendriksen2019treemetrizable], with connectedness in the ordinary sense, as the ATLAS
roadmap page *Tree-metrizable HGT networks with many reticulations* reads it. -/
def IsBiconnectedComponent (B : Graph V E) : Prop :=
  Maximal (fun K : Graph V E ↦ K ≤ N.toGraph ∧ K.toSimpleGraph.Connected ∧
    ∀ e ∈ E(K), (K.deleteEdges {e}).toSimpleGraph.Connected) B

-- Unfolds `HGTNetwork.IsBiconnectedComponent`.
theorem isBiconnectedComponent_iff {B : Graph V E} :
    N.IsBiconnectedComponent B ↔
      Maximal (fun K : Graph V E ↦ K ≤ N.toGraph ∧ K.toSimpleGraph.Connected ∧
        ∀ e ∈ E(K), (K.deleteEdges {e}).toSimpleGraph.Connected) B :=
  Iff.rfl

-- The biconnected components of an HGT network are the blobs of its underlying multigraph: its
-- maximal connected subgraphs that contain none of its cut edges.
theorem isBiconnectedComponent_iff_isBlob {B : Graph V E} :
    N.IsBiconnectedComponent B ↔ N.toGraph.IsBlob B := by
  -- a subgraph that stays connected after the removal of any one of its arcs has no cut edge
  have hno : ∀ K : Graph V E, K ≤ N.toGraph →
      (∀ e ∈ E(K), (K.deleteEdges {e}).toSimpleGraph.Connected) →
        ∀ e ∈ E(K), ¬ N.toGraph.IsBridge e := by
    intro K hK hdel e he hbr
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
    have hreach : Relation.ReflTransGen (K.deleteEdges {e}).Adj u v :=
      toSimpleGraph_reachable_iff.1
        ((hdel e he).preconnected ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩)
    exact (isBridge_iff_not_reachable (huv.mono hK)).1 hbr
      (Relation.ReflTransGen.mono (fun _ _ h ↦ h.mono (deleteEdges_mono_left hK _)) _ _ hreach)
  -- a blob stays connected after the removal of any one of its arcs
  have hblob : ∀ H, N.toGraph.IsBlob H →
      ∀ e ∈ E(H), (H.deleteEdges {e}).toSimpleGraph.Connected := by
    intro H hH e he
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
    obtain ⟨x, hx, hHeq⟩ := isBlob_iff.1 hH
    set G' := N.toGraph.deleteEdges {g | N.toGraph.IsBridge g}
    -- the blob is a closed subgraph of the multigraph without its cut edges
    have hCV : {y | Relation.ReflTransGen G'.Adj x y} ⊆ V(G') := by
      intro y hy
      induction hy with
      | refl => exact hx
      | tail _ hbc _ => exact hbc.right_mem
    have hclosed : H ≤c G' := by
      rw [hHeq]
      refine (edgeCut_eq_empty_iff hCV).1 (Set.eq_empty_of_forall_notMem fun g hg ↦ ?_)
      obtain ⟨a, b, hab, ha, hb⟩ := mem_edgeCut_iff.1 hg
      exact hb (Relation.ReflTransGen.tail ha ⟨g, hab⟩)
    have hnb : ¬ G'.IsBridge e :=
      not_isBridge_deleteEdges_of_finite (Set.toFinite _) (fun _ hg ↦ hg) (hH.not_isBridge he)
    have hnbH : ¬ H.IsBridge e := fun h ↦ hnb ((hclosed.isBridge_iff he).2 h)
    have huv' : Relation.ReflTransGen (H.deleteEdges {e}).Adj u v :=
      not_not.1 fun h ↦ hnbH ((isBridge_iff_not_reachable huv).2 h)
    have : Nonempty V(H.deleteEdges {e}) := ⟨⟨u, huv.left_mem⟩⟩
    exact ⟨fun a b ↦ toSimpleGraph_reachable_iff.2 (reflTransGen_deleteEdges_of_reachable huv huv'
      (toSimpleGraph_reachable_iff.1 (hH.connected.preconnected ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)))⟩
  constructor
  · rintro ⟨⟨hBG, hconn, hdel⟩, hmax⟩
    have hnoB := hno B hBG hdel
    obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
    set G' := N.toGraph.deleteEdges {g | N.toGraph.IsBridge g}
    -- as in the private `le_comp` of `MathlibExt/Combinatorics/Graph/Blob.lean`: a connected
    -- subgraph without cut edges through `x` lies in the blob of `x`
    have hBG' : B ≤ G' := ⟨hBG.vertexSet_mono, fun g a b h ↦ ⟨h.mono hBG, hnoB g h.edge_mem⟩⟩
    have hreach : ∀ y ∈ V(B), Relation.ReflTransGen G'.Adj x y := fun y hy ↦
      Relation.ReflTransGen.mono (fun _ _ h ↦ h.mono hBG') _ _
        (toSimpleGraph_reachable_iff.1 (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩))
    have hle : B ≤ G'.induce {y | Relation.ReflTransGen G'.Adj x y} :=
      ⟨fun y hy ↦ hreach y hy, fun g a b h ↦
        ⟨h.mono hBG', hreach a h.left_mem, hreach b h.right_mem⟩⟩
    have hH : N.toGraph.IsBlob (G'.induce {y | Relation.ReflTransGen G'.Adj x y}) :=
      isBlob_iff.2 ⟨x, hBG.vertexSet_mono hx, rfl⟩
    rwa [le_antisymm hle (hmax ⟨hH.le, hH.connected, hblob _ hH⟩ hle)]
  · intro hB
    exact ⟨⟨hB.le, hB.connected, hblob B hB⟩, fun K hK hle ↦
      hB.2 ⟨hK.1, hK.2.1, hno K hK.1 hK.2.2⟩ hle⟩

/-- **Level-2 HGT network.** An HGT network is level-2 when each of its biconnected components
contains at most two transfer arcs.

Source: introduced here, for the level-2 networks of [M. Hendriksen and A. Francis,
*Tree-metrizable HGT networks* (Corollary 4.4, p. 11, and Theorem 6.5,
p. 19)][hendriksen2019treemetrizable], which are used there without a definition. -/
def IsLevelTwo : Prop :=
  ∀ B, N.IsBiconnectedComponent B → (E(B) ∩ {e | N.IsTransfer e}).ncard ≤ 2

-- Unfolds `HGTNetwork.IsLevelTwo`.
theorem isLevelTwo_iff :
    N.IsLevelTwo ↔ ∀ B, N.IsBiconnectedComponent B → (E(B) ∩ {e | N.IsTransfer e}).ncard ≤ 2 :=
  Iff.rfl

/-- **Minimal support network.** Let $B$ be a subgraph of the underlying multigraph of an HGT
network $N$ on $X$, and call a vertex $v$ of $B$ deficient when fewer arcs of $B$ than arcs of $N$
leave it. An HGT network $M$ on $Y$ is a minimal support network of $B$ when it is obtained from $B$
by adding, for each deficient vertex $v$, a new leaf and a tree arc from $v$ to it, and by labelling
each new leaf with a taxon whose leaf in $N$ descends from $v$, distinct new leaves getting distinct
taxa.
Precisely, there are a map $\varphi$ from the vertices of $N$ to those of $M$, injective on the
vertices of $B$, a map $\psi$ from the arcs of $N$ to those of $M$, injective on the arcs of $B$,
and an injective map $\kappa$ from $Y$ to $X$, such that

* $\psi$ sends each arc of $B$ to an arc of $M$ whose tail and head are the images under
  $\varphi$ of its tail and head, and which is a transfer arc exactly when the arc of $B$ is;
* every other arc of $M$ is a tree arc from $\varphi(v)$, for a deficient vertex $v$, to a vertex
  outside the image of $B$, and each deficient vertex $v$ is the tail of exactly one arc from
  $\varphi(v)$ to a vertex outside the image of $B$;
* every vertex of $M$ is the image of a vertex of $B$ or the head of an arc from such an image;
* for every $y \in Y$, the leaf labelled $y$ in $M$ is the head of an arc from $\varphi(v)$, for a
  vertex $v$ of $B$ from which the leaf labelled $\kappa(y)$ in $N$ descends.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Definition 6.4,
p. 19)][hendriksen2019treemetrizable], where $B$ is a biconnected component. -/
def IsMinimalSupportNetwork (B : Graph V E) {Y W F : Type*} [Finite W] [Finite F]
    (M : HGTNetwork Y W F) : Prop :=
  ∃ (φ : V → W) (ψ : E → F) (κ : Y → X),
    Set.InjOn φ V(B) ∧ Set.InjOn ψ E(B) ∧ Function.Injective κ ∧
    (∀ e ∈ E(B), M.src (ψ e) = φ (N.src e) ∧ M.tgt (ψ e) = φ (N.tgt e) ∧
      (M.IsTransfer (ψ e) ↔ N.IsTransfer e)) ∧
    (∀ f, (∃ e ∈ E(B), ψ e = f) ∨
      (M.tgt f ∉ φ '' V(B) ∧ ¬ M.IsTransfer f ∧ ∃ v ∈ V(B), M.src f = φ v ∧
        Nat.card {e // e ∈ E(B) ∧ N.src e = v} < Nat.card {e // N.src e = v})) ∧
    (∀ v ∈ V(B), Nat.card {e // e ∈ E(B) ∧ N.src e = v} < Nat.card {e // N.src e = v} →
      ∃! f, M.src f = φ v ∧ M.tgt f ∉ φ '' V(B)) ∧
    (∀ u, u ∈ φ '' V(B) ∨ ∃ f, M.tgt f = u ∧ ∃ v ∈ V(B), M.src f = φ v) ∧
    ∀ y, ∃ f v, M.tgt f = M.leaf y ∧ v ∈ V(B) ∧ M.src f = φ v ∧
      Relation.ReflTransGen N.toDigraph.Adj v (N.leaf (κ y))

-- Unfolds `HGTNetwork.IsMinimalSupportNetwork`.
theorem isMinimalSupportNetwork_iff (B : Graph V E) {Y W F : Type*} [Finite W] [Finite F]
    (M : HGTNetwork Y W F) :
    N.IsMinimalSupportNetwork B M ↔ ∃ (φ : V → W) (ψ : E → F) (κ : Y → X),
      Set.InjOn φ V(B) ∧ Set.InjOn ψ E(B) ∧ Function.Injective κ ∧
      (∀ e ∈ E(B), M.src (ψ e) = φ (N.src e) ∧ M.tgt (ψ e) = φ (N.tgt e) ∧
        (M.IsTransfer (ψ e) ↔ N.IsTransfer e)) ∧
      (∀ f, (∃ e ∈ E(B), ψ e = f) ∨
        (M.tgt f ∉ φ '' V(B) ∧ ¬ M.IsTransfer f ∧ ∃ v ∈ V(B), M.src f = φ v ∧
          Nat.card {e // e ∈ E(B) ∧ N.src e = v} < Nat.card {e // N.src e = v})) ∧
      (∀ v ∈ V(B), Nat.card {e // e ∈ E(B) ∧ N.src e = v} < Nat.card {e // N.src e = v} →
        ∃! f, M.src f = φ v ∧ M.tgt f ∉ φ '' V(B)) ∧
      (∀ u, u ∈ φ '' V(B) ∨ ∃ f, M.tgt f = u ∧ ∃ v ∈ V(B), M.src f = φ v) ∧
      ∀ y, ∃ f v, M.tgt f = M.leaf y ∧ v ∈ V(B) ∧ M.src f = φ v ∧
        Relation.ReflTransGen N.toDigraph.Adj v (N.leaf (κ y)) :=
  Iff.rfl

/-- **Caterpillar underlying tree.** An HGT network has a caterpillar underlying tree when exactly
one of the clusters along its tree arcs has exactly two elements.

Source: introduced here, for the caterpillar trees of [M. Hendriksen and A. Francis,
*Tree-metrizable HGT networks* (p. 19)][hendriksen2019treemetrizable], the trees with exactly one
cherry, a cherry being two leaves that are children of one vertex (Definition 5.1, p. 11). -/
def HasCaterpillarUnderlyingTree : Prop :=
  Nat.card {C // C ∈ N.clusters N.treeArcs ∧ C.ncard = 2} = 1

-- Unfolds `HGTNetwork.HasCaterpillarUnderlyingTree`.
theorem hasCaterpillarUnderlyingTree_iff :
    N.HasCaterpillarUnderlyingTree ↔
      Nat.card {C // C ∈ N.clusters N.treeArcs ∧ C.ncard = 2} = 1 :=
  Iff.rfl

/-- **A caterpillar network has $n - 2$ non-trivial transfer arcs.** Let $n > 3$ and let $C$ be a
caterpillar network on the taxa $\{0, 1, \dots, n - 1\}$. Then exactly $n - 2$ transfer arcs of $C$
join two arcs of its underlying tree that are not adjacent once the root is suppressed.

Source: [M. Hendriksen and A. Francis, *Tree-metrizable HGT networks* (Section 5,
p. 11)][hendriksen2019treemetrizable]. -/
theorem IsCaterpillarNetwork.nontrivialCount_eq {n : ℕ} {C : HGTNetwork (Fin n) V E}
    (hC : C.IsCaterpillarNetwork) : C.nontrivialCount = n - 2 := by
  obtain ⟨hn, hcl, a, ha, htr, hends, -⟩ := hC
  have hI : ∀ k : ℕ, 1 ≤ k → k < n → {x : Fin n | x.val ≤ k} ∈ C.clusters C.treeArcs :=
    fun k hk1 hk2 ↦ by
      rw [hcl]
      exact Or.inl ⟨k, hk1, hk2, rfl⟩
  have hnot : ∀ i : Fin (n - 2),
      ¬ C.AdjacentArcs {x : Fin n | x.val = i.val} {x | x.val = n - 1} := by
    intro i
    have hi : i.val + 3 ≤ n := by
      have := i.isLt
      omega
    let xl : Fin n := ⟨n - 1, by omega⟩
    have hxl : xl ∈ {x : Fin n | x.val = n - 1} := rfl
    -- the leaf `{x | x = i}` lies strictly inside `{x | x ≤ n - 3}`, which lies strictly inside
    -- `{x | x ≤ n - 2}`, which lies strictly inside the set of all taxa
    have h1 : {x : Fin n | x.val = i.val} ⊂ {x : Fin n | x.val ≤ n - 3} := by
      refine ssubset_of_subset_not_superset (fun x hx ↦ ?_) (fun h ↦ ?_)
      · simp only [Set.mem_ofPred_eq] at hx ⊢
        omega
      · by_cases h0 : i.val = 0
        · have := h (show (⟨1, by omega⟩ : Fin n) ∈ {x : Fin n | x.val ≤ n - 3} from
            show 1 ≤ n - 3 by omega)
          simp only [Set.mem_ofPred_eq] at this
          omega
        · have := h (show (⟨0, by omega⟩ : Fin n) ∈ {x : Fin n | x.val ≤ n - 3} from
            show 0 ≤ n - 3 by omega)
          simp only [Set.mem_ofPred_eq] at this
          omega
    have h2 : {x : Fin n | x.val ≤ n - 3} ⊂ {x : Fin n | x.val ≤ n - 2} := by
      refine ssubset_of_subset_not_superset (fun x hx ↦ ?_) (fun h ↦ ?_)
      · simp only [Set.mem_ofPred_eq] at hx ⊢
        omega
      · have := h (show (⟨n - 2, by omega⟩ : Fin n) ∈ {x : Fin n | x.val ≤ n - 2} from
          show n - 2 ≤ n - 2 from le_rfl)
        simp only [Set.mem_ofPred_eq] at this
        omega
    have h3 : {x : Fin n | x.val ≤ n - 2} ⊂ Set.univ := by
      refine ssubset_of_subset_not_superset (Set.subset_univ _) (fun h ↦ ?_)
      have := h (Set.mem_univ xl)
      simp only [Set.mem_ofPred_eq, xl] at this
      omega
    have hmem2 := hI (n - 2) (by omega) (by omega)
    have hmem3 := hI (n - 3) (by omega) (by omega)
    -- the only member of the family strictly above `{x | x = n - 1}` is the set of all taxa
    have hup : ∀ P ∈ C.clusters C.treeArcs, {x : Fin n | x.val = n - 1} ⊂ P → P = Set.univ := by
      intro P hP hLP
      rw [hcl] at hP
      rcases hP with ⟨k, hk1, hk2, rfl⟩ | ⟨j, rfl⟩
      · have hk : n - 1 ≤ k := hLP.subset hxl
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have := x.isLt
        omega
      · exfalso
        have hj : xl = j := hLP.subset hxl
        refine hLP.not_subset fun x hx ↦ ?_
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← hj]
        exact hxl
    have hnotS : ¬ IsChildCluster (C.clusters C.treeArcs) Set.univ {x : Fin n | x.val = i.val} :=
      fun ⟨_, _, hcov⟩ ↦
        hcov.2 (c := ⟨_, hmem2⟩) (Subtype.mk_lt_mk.2 (h1.trans h2)) (Subtype.mk_lt_mk.2 h3)
    have hLc : {x : Fin n | x.val = n - 1}ᶜ = {x : Fin n | x.val ≤ n - 2} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      have := x.isLt
      omega
    rw [adjacentArcs_iff]
    rintro (⟨_, _, hcov⟩ | ⟨_, _, hcov⟩ | ⟨P, hPS, ⟨hP, _, hcovL⟩⟩ | ⟨hS, -⟩ | ⟨-, hLS⟩)
    · have := (Subtype.mk_lt_mk.1 hcov.1).subset hxl
      simp only [Set.mem_ofPred_eq, xl] at this
      omega
    · have := (Subtype.mk_lt_mk.1 hcov.1).subset (show (⟨i.val, by omega⟩ : Fin n) ∈
        {x : Fin n | x.val = i.val} from rfl)
      simp only [Set.mem_ofPred_eq] at this
      omega
    · obtain rfl := hup P hP (Subtype.mk_lt_mk.1 hcovL.1)
      exact hnotS hPS
    · exact hnotS hS
    · rw [hLc] at hLS
      obtain ⟨_, _, hcov⟩ := hLS
      exact hcov.2 (c := ⟨_, hmem3⟩) (Subtype.mk_lt_mk.2 h1) (Subtype.mk_lt_mk.2 h2)
  have hiff : ∀ e, C.IsNontrivialTransfer e ↔ e ∈ Set.range a := by
    intro e
    rw [isNontrivialTransfer_iff]
    refine ⟨fun h ↦ (htr e).1 h.1, ?_⟩
    rintro ⟨i, rfl⟩
    refine ⟨(htr _).2 ⟨i, rfl⟩, ?_⟩
    rw [(hends i).1, (hends i).2]
    exact hnot i
  rw [nontrivialCount_def, Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  change Nat.card (Set.range a) = n - 2
  rw [Nat.card_range_of_injective ha, Nat.card_eq_fintype_card, Fintype.card_fin]

end HGTNetwork

end Domains.Biology.Phylogenetics.TreeMetrizableHGTNetworks
