/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Order.Partition.Finpartition

/-!
# Phylogenetic trees defined by characters

A *phylogenetic $X$-tree* is a finite tree whose leaves are labelled bijectively by a set $X$ of
taxa and in which every vertex that is not a leaf has degree at least three; it is *binary* when
every such vertex has degree three. The *characters* on $X$ are its partitions into nonempty parts,
the states. Such a character is *convex* on a phylogenetic $X$-tree $T$ when the smallest subtrees
of $T$ containing the leaves of its different parts are pairwise vertex-disjoint. A set $\mathcal C$
of characters *defines* $T$ when all of them are convex on $T$ and, up to isomorphism, on no other
phylogenetic $X$-tree.

This file sets up these notions, together with internal subtrees, the snowflake and
caterpillars, for the characterization by Huber, Linz, Moulton and Semple of the binary
phylogenetic trees that are defined by at most three characters.

## Main definitions

* `PhylogeneticTree X`: a phylogenetic $X$-tree, and `PhylogeneticTree.Iso`, isomorphism of
  phylogenetic $X$-trees fixing the leaf labels.
* `PhylogeneticTree.ofUnrootedBinaryTree`: a binary phylogenetic $X$-tree
  (`UnrootedBinaryTree X`) as a phylogenetic $X$-tree; it is also a coercion.
* `PhylogeneticTree.spanningVertices`: the vertices on the paths between the leaves of a set $A$
  of taxa, which stand for the source's minimal subtree $T(A)$.
* `PhylogeneticTree.IsConvex`, `PhylogeneticTree.IsDefinedBy` and
  `PhylogeneticTree.IsDefinedByAtMost`: convex characters, defining sets of characters, and trees
  defined by a set of at most $k$ characters.
* `PhylogeneticTree.HasInternalSubtree`: an internal subtree isomorphic to a given tree.
* `PhylogeneticTree.IsCaterpillar`: every vertex that is not a leaf is adjacent to a leaf.
* `snowflake`: the source's snowflake (Figure 1(b)), as a graph on ten vertices with nine
  edges.

## Implementation notes

* A character on $X$ is a `Finpartition` of `Finset.univ : Finset X`: its parts are nonempty,
  pairwise disjoint and cover $X$.
* `PhylogeneticTree X` asks that every vertex that is not a leaf have degree at least three; the
  source (§2, p. 4) works with $|X| \ge 3$ and asks that no vertex have degree two.
* `spanningVertices` takes the vertices on the paths between the leaves of $A$ to stand for the
  vertex set of the source's $T(A)$, the smallest subtree containing the leaves of $A$ (§2, p. 4).
* `IsDefinedBy` quantifies over all phylogenetic $X$-trees, not only binary ones, as the source's
  definition of a defining set does (§2, p. 5).
* `HasInternalSubtree T H` asks that $H$ be a tree and that some copy of $H$ in $T$ have internal
  edges only; the internal subtrees of the source (§1, p. 3) are the subtrees of $T$ whose edges
  are all internal.
* The 3-star of the source (§1, p. 3), a centre joined to three leaves, is taken to be Mathlib's
  `SimpleGraph.starGraph (0 : Fin 4)`.
* The definitions' bodies are not exposed to importing modules; each definition has a public
  unfolding lemma: `PhylogeneticTree.iso_iff`, `PhylogeneticTree.ofUnrootedBinaryTree_def`,
  `PhylogeneticTree.mem_spanningVertices`, `PhylogeneticTree.isConvex_iff`,
  `PhylogeneticTree.isDefinedBy_iff`, `PhylogeneticTree.isDefinedByAtMost_iff`,
  `PhylogeneticTree.hasInternalSubtree_iff`, `PhylogeneticTree.isCaterpillar_iff` and
  `snowflake_def`.
* `isDefinedByAtMost_characterization_of_card_le_two` states, for at most two taxa, the
  conclusions of the characterization of the binary phylogenetic trees defined by at most three
  characters, which the source states for at least three taxa (§2, p. 4).
* `PhylogeneticTree` and `PhylogeneticTree.Iso` adapt `UnrootedBinaryTree` and
  `UnrootedBinaryTree.Iso` of `MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount`: the
  same fields and field docstrings, with degree at least three in place of degree three away from
  the leaves (`PhyloTree` and `PhyloTree.Iso` of `WantedExt.Biology.RFOptimalRefinementWanted`
  have the same fields, one of them named differently, and the same definition).
  `spanningVertices` adapts `spanVerts` of `CSLibExt.Complexity.NPComplete.TBRDistanceDefs` from
  binary phylogenetic trees to all phylogenetic trees.

## References

* [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most three
  characters* (§1, pp. 2–3; §2, pp. 4–5)][huber2023threecharacters]
-/

public section

namespace Domains.Biology.Phylogenetics.DefiningCharacters

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

/-- **Phylogenetic trees.** A phylogenetic $X$-tree is a finite tree $G$ on a vertex type $V$ whose
vertices of degree one (its leaves) are labelled bijectively by the taxa $X$ (`label`), and whose
other vertices all have degree at least three.

Source: introduced here, for the phylogenetic $X$-trees of [K. T. Huber, S. Linz, V. Moulton and
C. Semple, *Phylogenetic trees defined by at most three characters* (§2,
p. 4)][huber2023threecharacters], which are defined there, for $|X| \ge 3$, as the trees whose
leaves form the set $X$ and in which no vertex has degree two. -/
structure PhylogeneticTree (X : Type) : Type 1 where
  /-- The vertex type. -/
  V : Type
  /-- The vertex type is finite. -/
  [fintype : Fintype V]
  /-- The tree. -/
  G : SimpleGraph V
  /-- Adjacency is decidable (so that degrees are defined). -/
  [decRel : DecidableRel G.Adj]
  /-- `G` is a tree. -/
  isTree : G.IsTree
  /-- The bijective labelling of the leaves by the taxa. -/
  label : X ≃ {v : V // G.degree v = 1}
  /-- Every vertex that is not a leaf has degree at least three. -/
  three_le_degree : ∀ v, G.degree v ≠ 1 → 3 ≤ G.degree v

attribute [instance] PhylogeneticTree.fintype PhylogeneticTree.decRel

namespace PhylogeneticTree

variable {X : Type}

/-- **Isomorphic phylogenetic trees.** Two phylogenetic $X$-trees $T$ and $T'$ are isomorphic when
some graph isomorphism from $T$ to $T'$ sends the leaf labelled by each taxon $x \in X$ in $T$ to
the leaf labelled by $x$ in $T'$.

Source: [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most
three characters* (§2, p. 5)][huber2023threecharacters]. -/
def Iso (T T' : PhylogeneticTree X) : Prop :=
  ∃ e : T.G ≃g T'.G, ∀ x, e (T.label x) = T'.label x

-- Unfolds `Iso`, whose body is not exposed to importing modules.
theorem iso_iff (T T' : PhylogeneticTree X) :
    T.Iso T' ↔ ∃ e : T.G ≃g T'.G, ∀ x, e (T.label x) = T'.label x :=
  Iff.rfl

/-- **Binary phylogenetic trees as phylogenetic trees.** A binary phylogenetic $X$-tree, a finite
tree whose leaves are labelled bijectively by $X$ and whose other vertices all have degree three,
seen as a phylogenetic $X$-tree with the same vertices, edges and leaf labels.

Source: introduced here, for the binary phylogenetic trees of [K. T. Huber, S. Linz, V. Moulton
and C. Semple, *Phylogenetic trees defined by at most three characters* (§2,
p. 4)][huber2023threecharacters], which are defined there as the phylogenetic trees whose vertices
that are not leaves all have degree three. -/
@[coe] def ofUnrootedBinaryTree (T : UnrootedBinaryTree X) : PhylogeneticTree X where
  V := T.V
  G := T.G
  isTree := T.isTree
  label := T.label
  three_le_degree v hv := (T.degree_eq_three v hv).ge

-- Unfolds the coercion `ofUnrootedBinaryTree`: the binary tree's vertices, edges and labels.
theorem ofUnrootedBinaryTree_def (T : UnrootedBinaryTree X) :
    ofUnrootedBinaryTree T =
      ⟨T.V, T.G, T.isTree, T.label, fun v hv => (T.degree_eq_three v hv).ge⟩ := by
  unfold ofUnrootedBinaryTree
  rfl

instance instCoeUnrootedBinaryTree : Coe (UnrootedBinaryTree X) (PhylogeneticTree X) :=
  ⟨ofUnrootedBinaryTree⟩

/-- **Vertices on the paths between the leaves of a set of taxa.** For a phylogenetic $X$-tree
$T$ and a set $A \subseteq X$, the vertices of $T$ that lie on a path of $T$ between the leaves
labelled by two (not necessarily distinct) taxa of $A$; for empty $A$ there are none.

Source: introduced here, for the minimal subtree $T(A)$ of [K. T. Huber, S. Linz, V. Moulton and
C. Semple, *Phylogenetic trees defined by at most three characters* (§2,
p. 4)][huber2023threecharacters], which is defined there, for nonempty $A$, as the smallest subtree
of $T$ that contains the leaves labelled by the elements of $A$. -/
def spanningVertices (T : PhylogeneticTree X) (A : Finset X) : Set T.V :=
  {v | ∃ a ∈ A, ∃ b ∈ A, ∃ p : T.G.Walk (T.label a) (T.label b), p.IsPath ∧ v ∈ p.support}

-- Unfolds membership in `spanningVertices`.
theorem mem_spanningVertices (T : PhylogeneticTree X) (A : Finset X) (v : T.V) :
    v ∈ T.spanningVertices A ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ p : T.G.Walk (T.label a) (T.label b), p.IsPath ∧ v ∈ p.support :=
  Iff.rfl

variable [Fintype X] [DecidableEq X]

/-- **Convex characters.** Let $T$ be a phylogenetic $X$-tree and $\chi$ a character on $X$, that
is, a partition of $X$ into nonempty parts. Then $\chi$ is convex on $T$ when, for any two
distinct parts $A$ and $B$ of $\chi$, no vertex of $T$ lies both on the smallest subtree $T(A)$
containing the leaves labelled by elements of $A$ and on the smallest subtree $T(B)$ containing
those labelled by elements of $B$.

Source: [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most
three characters* (§2, p. 5)][huber2023threecharacters]. -/
def IsConvex (T : PhylogeneticTree X) (χ : Finpartition (Finset.univ : Finset X)) : Prop :=
  ∀ A ∈ χ.parts, ∀ B ∈ χ.parts, A ≠ B →
    Disjoint (T.spanningVertices A) (T.spanningVertices B)

-- Unfolds `IsConvex`.
theorem isConvex_iff (T : PhylogeneticTree X) (χ : Finpartition (Finset.univ : Finset X)) :
    T.IsConvex χ ↔ ∀ A ∈ χ.parts, ∀ B ∈ χ.parts, A ≠ B →
      Disjoint (T.spanningVertices A) (T.spanningVertices B) :=
  Iff.rfl

/-- **Sets of characters defining a phylogenetic tree.** Let $T$ be a phylogenetic $X$-tree and
$\mathcal C$ a set of characters on $X$ (partitions of $X$ into nonempty parts). Then
$\mathcal C$ defines $T$ when every character of $\mathcal C$ is convex on $T$, and every
phylogenetic $X$-tree on which every character of $\mathcal C$ is convex is isomorphic to $T$ by
a graph isomorphism preserving the leaf labels.

Source: [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most
three characters* (§2, p. 5)][huber2023threecharacters]. -/
def IsDefinedBy (T : PhylogeneticTree X) (C : Finset (Finpartition (Finset.univ : Finset X))) :
    Prop :=
  (∀ χ ∈ C, T.IsConvex χ) ∧ ∀ T' : PhylogeneticTree X, (∀ χ ∈ C, T'.IsConvex χ) → T'.Iso T

-- Unfolds `IsDefinedBy`.
theorem isDefinedBy_iff (T : PhylogeneticTree X)
    (C : Finset (Finpartition (Finset.univ : Finset X))) :
    T.IsDefinedBy C ↔ (∀ χ ∈ C, T.IsConvex χ) ∧
      ∀ T' : PhylogeneticTree X, (∀ χ ∈ C, T'.IsConvex χ) → T'.Iso T :=
  Iff.rfl

/-- **Phylogenetic trees defined by at most $k$ characters.** For a natural number $k$, a
phylogenetic $X$-tree $T$ is defined by at most $k$ characters when some set $\mathcal C$ of at
most $k$ characters on $X$ (partitions of $X$ into nonempty parts) defines $T$: every character of
$\mathcal C$ is convex on $T$, and every phylogenetic $X$-tree on which every character of
$\mathcal C$ is convex is isomorphic to $T$ by a graph isomorphism preserving the leaf labels.

Source: [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most
three characters* (§1, Theorems 1 and 2, p. 3; §2, p. 5)][huber2023threecharacters]. -/
def IsDefinedByAtMost (k : ℕ) (T : PhylogeneticTree X) : Prop :=
  ∃ C : Finset (Finpartition (Finset.univ : Finset X)), C.card ≤ k ∧ T.IsDefinedBy C

-- Unfolds `IsDefinedByAtMost`.
theorem isDefinedByAtMost_iff (k : ℕ) (T : PhylogeneticTree X) :
    T.IsDefinedByAtMost k ↔
      ∃ C : Finset (Finpartition (Finset.univ : Finset X)), C.card ≤ k ∧ T.IsDefinedBy C :=
  Iff.rfl

omit [Fintype X] [DecidableEq X]

/-- **Internal subtrees isomorphic to a tree.** A phylogenetic tree $T$ has an internal subtree
isomorphic to a graph $H$ when $H$ is a tree (a nonempty connected graph without cycles) and some
injective map $f$ from the vertices of $H$ to the vertices of $T$ sends every edge $\{a, b\}$ of
$H$ to an edge $\{f(a), f(b)\}$ of $T$ that is internal, meaning that neither $f(a)$ nor $f(b)$ is a
leaf of $T$.

Source: introduced here, for the internal subtrees of [K. T. Huber, S. Linz, V. Moulton and
C. Semple, *Phylogenetic trees defined by at most three characters* (§1,
p. 3)][huber2023threecharacters], which calls an edge internal when it is not pendant and a subtree
internal when it consists of internal edges; the internal subtrees it considers are isomorphic to
the snowflake or to the 3-star. -/
def HasInternalSubtree {W : Type*} (T : PhylogeneticTree X) (H : SimpleGraph W) : Prop :=
  H.IsTree ∧ ∃ f : H.Copy T.G, ∀ a b, H.Adj a b → T.G.degree (f a) ≠ 1 ∧ T.G.degree (f b) ≠ 1

-- Unfolds `HasInternalSubtree`.
theorem hasInternalSubtree_iff {W : Type*} (T : PhylogeneticTree X) (H : SimpleGraph W) :
    T.HasInternalSubtree H ↔ H.IsTree ∧
      ∃ f : H.Copy T.G, ∀ a b, H.Adj a b → T.G.degree (f a) ≠ 1 ∧ T.G.degree (f b) ≠ 1 :=
  Iff.rfl

/-- **Caterpillars.** A caterpillar is a phylogenetic tree each of whose vertices other than the
leaves has a leaf among its neighbours.

Source: introduced here, for the caterpillars of [K. T. Huber, S. Linz, V. Moulton and C. Semple,
*Phylogenetic trees defined by at most three characters* (§2, p. 4)][huber2023threecharacters],
which are defined there among the binary phylogenetic trees only, as those in which each vertex
that is not a leaf has a leaf among its neighbours. -/
def IsCaterpillar (T : PhylogeneticTree X) : Prop :=
  ∀ v, T.G.degree v ≠ 1 → ∃ w, T.G.Adj v w ∧ T.G.degree w = 1

-- Unfolds `IsCaterpillar`.
theorem isCaterpillar_iff (T : PhylogeneticTree X) :
    T.IsCaterpillar ↔ ∀ v, T.G.degree v ≠ 1 → ∃ w, T.G.Adj v w ∧ T.G.degree w = 1 :=
  Iff.rfl

end PhylogeneticTree

/-- **The snowflake.** The graph on the vertices $0, 1, \dots, 9$ whose nine edges are $\{0, 1\}$,
$\{0, 2\}$, $\{0, 3\}$, $\{1, 4\}$, $\{1, 5\}$, $\{2, 6\}$, $\{2, 7\}$, $\{3, 8\}$ and
$\{3, 9\}$: a centre $0$ whose three neighbours $1$, $2$ and $3$ each have two further
neighbours.

Source: [K. T. Huber, S. Linz, V. Moulton and C. Semple, *Phylogenetic trees defined by at most
three characters* (§1, p. 3, and Figure 1(b))][huber2023threecharacters]. -/
def snowflake : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5), s(2, 6), s(2, 7), s(3, 8), s(3, 9)}

-- Unfolds `snowflake`.
theorem snowflake_def : snowflake = SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5), s(2, 6), s(2, 7), s(3, 8), s(3, 9)} := by
  unfold snowflake
  rfl

/-! ### Phylogenetic trees on at most two taxa -/

namespace PhylogeneticTree

variable {X : Type} [Fintype X]

-- In a phylogenetic tree the leaves outnumber the other vertices by at least two: the degrees sum
-- to twice the number of edges, which is one less than the number of vertices, and every vertex
-- that is not a leaf has degree at least three.
private theorem card_ne_one_add_two_le (T : PhylogeneticTree X) :
    Fintype.card {v // T.G.degree v ≠ 1} + 2 ≤ Fintype.card X := by
  classical
  have hsum := T.G.sum_degrees_eq_twice_card_edges
  have htree := T.isTree.card_edgeFinset
  have hX : Fintype.card X = (Finset.univ.filter fun v => T.G.degree v = 1).card := by
    rw [Fintype.card_congr T.label, Fintype.card_subtype]
  have hM : Fintype.card {v // T.G.degree v ≠ 1} =
      (Finset.univ.filter fun v => ¬ T.G.degree v = 1).card := Fintype.card_subtype _
  have hn := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T.V))
    (fun v => T.G.degree v = 1)
  have hleaf : ∑ v ∈ Finset.univ.filter (fun v => T.G.degree v = 1), T.G.degree v =
      (Finset.univ.filter fun v => T.G.degree v = 1).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2
  have hint : (Finset.univ.filter fun v => ¬ T.G.degree v = 1).card * 3 ≤
      ∑ v ∈ Finset.univ.filter (fun v => ¬ T.G.degree v = 1), T.G.degree v := by
    have := Finset.card_nsmul_le_sum (Finset.univ.filter fun v => ¬ T.G.degree v = 1)
      (fun v => T.G.degree v) 3 fun v hv => T.three_le_degree v (Finset.mem_filter.1 hv).2
    simpa using this
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset T.V)
    (fun v => T.G.degree v = 1) (fun v => T.G.degree v)
  rw [Finset.card_univ] at hn
  omega

private theorem degree_eq_one_of_card_le_two (T : PhylogeneticTree X)
    (hX : Fintype.card X ≤ 2) (v : T.V) : T.G.degree v = 1 := by
  have h := T.card_ne_one_add_two_le
  have h0 : Fintype.card {v // T.G.degree v ≠ 1} = 0 := by omega
  by_contra hv
  exact (Fintype.card_eq_zero_iff.1 h0).false ⟨v, hv⟩

private theorem card_V_eq_card_of_card_le_two (T : PhylogeneticTree X)
    (hX : Fintype.card X ≤ 2) : Fintype.card T.V = Fintype.card X := by
  rw [Fintype.card_congr T.label,
    Fintype.card_congr (Equiv.subtypeUnivEquiv (T.degree_eq_one_of_card_le_two hX))]

private theorem adj_iff_ne_of_card_le_two (T : PhylogeneticTree X)
    (hX : Fintype.card X ≤ 2) {u w : T.V} : T.G.Adj u w ↔ u ≠ w := by
  classical
  refine ⟨T.G.ne_of_adj, fun huw => ?_⟩
  obtain ⟨z, hz⟩ := (T.G.degree_pos_iff_exists_adj u).1
    (by rw [T.degree_eq_one_of_card_le_two hX u]; exact Nat.one_pos)
  by_cases hzw : z = w
  · exact hzw ▸ hz
  · have h3 : ({u, w, z} : Finset T.V).card = 3 :=
      Finset.card_eq_three.2 ⟨u, w, z, huw, T.G.ne_of_adj hz, Ne.symm hzw, rfl⟩
    have := Finset.card_le_univ ({u, w, z} : Finset T.V)
    rw [h3, T.card_V_eq_card_of_card_le_two hX] at this
    omega

private theorem iso_of_card_le_two (T T' : PhylogeneticTree X)
    (hX : Fintype.card X ≤ 2) : T.Iso T' := by
  let e : T.V ≃ T'.V :=
    ((Equiv.subtypeUnivEquiv (T.degree_eq_one_of_card_le_two hX)).symm.trans
      T.label.symm).trans (T'.label.trans
        (Equiv.subtypeUnivEquiv (T'.degree_eq_one_of_card_le_two hX)))
  refine ⟨⟨e, ?_⟩, fun x => ?_⟩
  · intro u w
    rw [T.adj_iff_ne_of_card_le_two hX, T'.adj_iff_ne_of_card_le_two hX, ne_eq, ne_eq,
      e.apply_eq_iff_eq]
  · simp [e, Equiv.subtypeUnivEquiv]

private theorem not_hasInternalSubtree_of_card_le_two (T : PhylogeneticTree X)
    (hX : Fintype.card X ≤ 2) {W : Type*} {H : SimpleGraph W} {a b : W} (hab : H.Adj a b) :
    ¬ T.HasInternalSubtree H :=
  fun ⟨_, _, hf⟩ => (hf a b hab).1 (T.degree_eq_one_of_card_le_two hX _)

private theorem isDefinedByAtMost_of_card_le_two [DecidableEq X] (T : PhylogeneticTree X)
    (hX : Fintype.card X ≤ 2) (k : ℕ) : T.IsDefinedByAtMost k :=
  ⟨∅, by simp, by simp, fun T' _ => iso_of_card_le_two T' T hX⟩

end PhylogeneticTree

open PhylogeneticTree in
-- The conclusions of the characterization of the binary phylogenetic trees defined by at most
-- three characters, for at most two taxa, outside the source's standing assumption of at least
-- three taxa: every phylogenetic tree on at most two taxa has two taxa and a single edge, the empty
-- set of characters defines it, and it has no internal edge.
theorem isDefinedByAtMost_characterization_of_card_le_two {X : Type} [Fintype X]
    [DecidableEq X] (hX : Fintype.card X ≤ 2) :
    (∀ T : UnrootedBinaryTree X,
      (IsDefinedByAtMost 3 (T : PhylogeneticTree X) ↔
        ¬ HasInternalSubtree (T : PhylogeneticTree X) snowflake) ∧
      (IsDefinedByAtMost 2 (T : PhylogeneticTree X) ↔
        ¬ HasInternalSubtree (T : PhylogeneticTree X) (SimpleGraph.starGraph (0 : Fin 4))) ∧
      (¬ HasInternalSubtree (T : PhylogeneticTree X) (SimpleGraph.starGraph (0 : Fin 4)) ↔
        IsCaterpillar (T : PhylogeneticTree X)) ∧
      (¬ IsDefinedByAtMost 3 (T : PhylogeneticTree X) → 12 ≤ Fintype.card X) ∧
      (Fintype.card X = 12 → (¬ IsDefinedByAtMost 3 (T : PhylogeneticTree X) ↔
        Nonempty (T.G.induce {v | T.G.degree v ≠ 1} ≃g snowflake)))) ∧
    (Fintype.card X = 12 →
      ∃ T : UnrootedBinaryTree X, ¬ IsDefinedByAtMost 3 (T : PhylogeneticTree X)) := by
  have hsnow : snowflake.Adj 0 1 := by simp [snowflake]
  have hstar : (SimpleGraph.starGraph (0 : Fin 4)).Adj 0 1 :=
    SimpleGraph.starGraph_adj.2 ⟨by decide, Or.inl rfl⟩
  refine ⟨fun T => ?_, fun h12 => absurd h12 (by omega)⟩
  have h3 := (T : PhylogeneticTree X).isDefinedByAtMost_of_card_le_two hX 3
  have h2 := (T : PhylogeneticTree X).isDefinedByAtMost_of_card_le_two hX 2
  have hns := (T : PhylogeneticTree X).not_hasInternalSubtree_of_card_le_two hX hsnow
  have hnt := (T : PhylogeneticTree X).not_hasInternalSubtree_of_card_le_two hX hstar
  have hcat : IsCaterpillar (T : PhylogeneticTree X) := fun v hv =>
    absurd ((T : PhylogeneticTree X).degree_eq_one_of_card_le_two hX v) hv
  exact ⟨⟨fun _ => hns, fun _ => h3⟩, ⟨fun _ => hnt, fun _ => h2⟩, ⟨fun _ => hcat, fun _ => hnt⟩,
    fun h => absurd h3 h, fun h12 => absurd h12 (by omega)⟩

end Domains.Biology.Phylogenetics.DefiningCharacters
