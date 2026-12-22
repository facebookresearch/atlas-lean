/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# The display graph of two phylogenetic trees

For two unrooted binary phylogenetic trees `T₁` and `T₂` on the same taxa `X`, the display graph
`D(T₁, T₂)` is obtained from the disjoint union of the two trees by identifying the two leaves
with the same label. Its vertices are the taxa, the internal vertices of `T₁` and the internal
vertices of `T₂`.

## Main definitions

* `Domains.Biology.Phylogenetics.DisplayGraph.displayGraph T₁ T₂`: the display graph.
* `IsCherry`, `IsLeafChain`: cherries and chains.
* `IsSuppressedSpan`, `ReductionStep`, `IsReducedPair`: the subtree spanned by some vertices with
  its degree-two vertices suppressed, the cherry and common chain reductions of a pair of trees,
  and pairs to which neither applies.

## Main results

* `Domains.Biology.Phylogenetics.DisplayGraph.displayGraph_connected`: the display graph is
  connected.
* `Domains.Biology.Phylogenetics.DisplayGraph.not_displayGraph_adj_fst_snd`: no edge joins an
  internal vertex of `T₁` to an internal vertex of `T₂`.

## References

* [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a treewidth
  story* (Section 5.1, pp. 18–19: unrooted binary phylogenetic trees, their display graph and the
  subtree and common chain reductions)][chaplick2024snakes] (not read; unverified)
-/

public section

namespace Domains.Biology.Phylogenetics.DisplayGraph

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount SimpleGraph

variable {X : Type}

/-- **Display graph.** Let $T_1$ and $T_2$ be unrooted binary phylogenetic trees on the taxa $X$:
trees whose leaves are labelled bijectively by $X$ and whose other vertices have degree $3$. Their
display graph $D(T_1, T_2)$ is obtained from the disjoint union of $T_1$ and $T_2$ by identifying,
for every taxon $x$, the leaf of $T_1$ and the leaf of $T_2$ labelled $x$. Its vertices are the
taxa, the internal vertices of $T_1$ and the internal vertices of $T_2$ (the vertices of degree
other than $1$): the set $X \sqcup I_1 \sqcup I_2$, where $I_m$ is the set of internal vertices of
$T_m$, on the type `X ⊕ ({v // degree v ≠ 1 in T₁} ⊕ {v // degree v ≠ 1 in T₂})`. A vertex of $T_1$
or $T_2$ stands for its label if it is a leaf, and for itself otherwise. Two vertices of
$D(T_1, T_2)$ are adjacent when they stand for adjacent vertices of $T_1$ or for adjacent vertices
of $T_2$. As a simple graph, it has at most one edge between two vertices: when $|X| = 2$, the edges
of the two trees, each a single edge between the two leaves, give one edge.

Source: [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a
treewidth story* (Section 5.1, p. 18)][chaplick2024snakes] (not read; unverified). -/
def displayGraph (T₁ T₂ : UnrootedBinaryTree X) :
    SimpleGraph (X ⊕ ({v : T₁.V // T₁.G.degree v ≠ 1} ⊕ {v : T₂.V // T₂.G.degree v ≠ 1})) :=
  fromRel fun a b =>
    (∃ u v, T₁.G.Adj u v ∧
      (if h : T₁.G.degree u = 1 then Sum.inl (T₁.label.symm ⟨u, h⟩) else Sum.inr (Sum.inl ⟨u, h⟩))
        = a ∧
      (if h : T₁.G.degree v = 1 then Sum.inl (T₁.label.symm ⟨v, h⟩) else Sum.inr (Sum.inl ⟨v, h⟩))
        = b) ∨
    ∃ u v, T₂.G.Adj u v ∧
      (if h : T₂.G.degree u = 1 then Sum.inl (T₂.label.symm ⟨u, h⟩) else Sum.inr (Sum.inr ⟨u, h⟩))
        = a ∧
      (if h : T₂.G.degree v = 1 then Sum.inl (T₂.label.symm ⟨v, h⟩) else Sum.inr (Sum.inr ⟨v, h⟩))
        = b

variable (T₁ T₂ : UnrootedBinaryTree X)

-- An unrooted binary phylogenetic tree has a leaf: if every vertex had degree `3`, the degrees
-- would sum to three times the number of vertices, more than twice the number of edges.
private theorem nonempty_taxa (T : UnrootedBinaryTree X) : Nonempty X := by
  classical
  by_contra hX
  rw [not_nonempty_iff] at hX
  have h3 : ∀ v, T.G.degree v = 3 := fun v =>
    T.degree_eq_three v fun h1 => hX.elim (T.label.symm ⟨v, h1⟩)
  have hsum := T.G.sum_degrees_eq_twice_card_edges
  have hcard := T.isTree.card_edgeFinset
  simp only [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- **The vertex that a vertex of the first tree stands for.** For unrooted binary phylogenetic
trees $T_1$ and $T_2$ on the taxa $X$ and a vertex $v$ of $T_1$, `ofFst T₁ T₂ v` is the vertex of
the display graph $D(T_1, T_2)$ that $v$ stands for: the taxon labelling $v$ if $v$ is a leaf (a
vertex of degree $1$), and $v$ itself, as an internal vertex of $T_1$, otherwise.

Source: introduced here. -/
def ofFst (v : T₁.V) :
    X ⊕ ({v : T₁.V // T₁.G.degree v ≠ 1} ⊕ {v : T₂.V // T₂.G.degree v ≠ 1}) :=
  if h : T₁.G.degree v = 1 then Sum.inl (T₁.label.symm ⟨v, h⟩) else Sum.inr (Sum.inl ⟨v, h⟩)

/-- **The vertex that a vertex of the second tree stands for.** For unrooted binary phylogenetic
trees $T_1$ and $T_2$ on the taxa $X$ and a vertex $v$ of $T_2$, `ofSnd T₁ T₂ v` is the vertex of
the display graph $D(T_1, T_2)$ that $v$ stands for: the taxon labelling $v$ if $v$ is a leaf (a
vertex of degree $1$), and $v$ itself, as an internal vertex of $T_2$, otherwise.

Source: introduced here. -/
def ofSnd (v : T₂.V) :
    X ⊕ ({v : T₁.V // T₁.G.degree v ≠ 1} ⊕ {v : T₂.V // T₂.G.degree v ≠ 1}) :=
  if h : T₂.G.degree v = 1 then Sum.inl (T₂.label.symm ⟨v, h⟩) else Sum.inr (Sum.inr ⟨v, h⟩)

/-- **A leaf of the first tree stands for its taxon.** For unrooted binary phylogenetic trees $T_1$
and $T_2$ on the taxa $X$ and a vertex $v$ of $T_1$ of degree $1$, `ofFst T₁ T₂ v` is the taxon
labelling $v$.

Source: derived here. -/
theorem ofFst_of_degree_eq_one {v : T₁.V} (h : T₁.G.degree v = 1) :
    ofFst T₁ T₂ v = Sum.inl (T₁.label.symm ⟨v, h⟩) := by
  simp [ofFst, h]

/-- **An internal vertex of the first tree stands for itself.** For unrooted binary phylogenetic
trees $T_1$ and $T_2$ on the taxa $X$ and a vertex $v$ of $T_1$ whose degree is not $1$,
`ofFst T₁ T₂ v` is $v$, as an internal vertex of $T_1$.

Source: derived here. -/
theorem ofFst_of_degree_ne_one {v : T₁.V} (h : T₁.G.degree v ≠ 1) :
    ofFst T₁ T₂ v = Sum.inr (Sum.inl ⟨v, h⟩) := by
  simp [ofFst, h]

/-- **A leaf of the second tree stands for its taxon.** For unrooted binary phylogenetic trees
$T_1$ and $T_2$ on the taxa $X$ and a vertex $v$ of $T_2$ of degree $1$, `ofSnd T₁ T₂ v` is the
taxon labelling $v$.

Source: derived here. -/
theorem ofSnd_of_degree_eq_one {v : T₂.V} (h : T₂.G.degree v = 1) :
    ofSnd T₁ T₂ v = Sum.inl (T₂.label.symm ⟨v, h⟩) := by
  simp [ofSnd, h]

/-- **An internal vertex of the second tree stands for itself.** For unrooted binary phylogenetic
trees $T_1$ and $T_2$ on the taxa $X$ and a vertex $v$ of $T_2$ whose degree is not $1$,
`ofSnd T₁ T₂ v` is $v$, as an internal vertex of $T_2$.

Source: derived here. -/
theorem ofSnd_of_degree_ne_one {v : T₂.V} (h : T₂.G.degree v ≠ 1) :
    ofSnd T₁ T₂ v = Sum.inr (Sum.inr ⟨v, h⟩) := by
  simp [ofSnd, h]

/-- **Adjacency in the display graph.** For unrooted binary phylogenetic trees $T_1$ and $T_2$ on
the taxa $X$, two vertices $a$ and $b$ of the display graph $D(T_1, T_2)$ are adjacent exactly
when they differ and they are the vertices that two adjacent vertices of $T_1$ stand for, or the
vertices that two adjacent vertices of $T_2$ stand for (`ofFst`, `ofSnd`).

Source: derived here. -/
theorem displayGraph_adj
    (a b : X ⊕ ({v : T₁.V // T₁.G.degree v ≠ 1} ⊕ {v : T₂.V // T₂.G.degree v ≠ 1})) :
    (displayGraph T₁ T₂).Adj a b ↔ a ≠ b ∧
      ((∃ u v, T₁.G.Adj u v ∧ ofFst T₁ T₂ u = a ∧ ofFst T₁ T₂ v = b) ∨
        ∃ u v, T₂.G.Adj u v ∧ ofSnd T₁ T₂ u = a ∧ ofSnd T₁ T₂ v = b) := by
  rw [displayGraph, fromRel_adj]
  constructor
  · rintro ⟨hne, hab | (⟨u, v, huv, hu, hv⟩ | ⟨u, v, huv, hu, hv⟩)⟩
    · exact ⟨hne, hab⟩
    · exact ⟨hne, Or.inl ⟨v, u, huv.symm, hv, hu⟩⟩
    · exact ⟨hne, Or.inr ⟨v, u, huv.symm, hv, hu⟩⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

-- The leaf labelled `x` stands for `x`.
private theorem ofFst_label (x : X) : ofFst T₁ T₂ (T₁.label x) = Sum.inl x := by
  simp [ofFst, (T₁.label x).2]

private theorem ofSnd_label (x : X) : ofSnd T₁ T₂ (T₂.label x) = Sum.inl x := by
  simp [ofSnd, (T₂.label x).2]

private theorem ofFst_injective : Function.Injective (ofFst T₁ T₂) := by
  intro u v huv
  simp only [ofFst] at huv
  split_ifs at huv <;> simpa using huv

private theorem ofSnd_injective : Function.Injective (ofSnd T₁ T₂) := by
  intro u v huv
  simp only [ofSnd] at huv
  split_ifs at huv <;> simpa using huv

-- Each tree maps into the display graph.
private def homFst : T₁.G →g displayGraph T₁ T₂ where
  toFun := ofFst T₁ T₂
  map_rel' {u v} h := (fromRel_adj _ _ _).2
    ⟨fun he => T₁.G.ne_of_adj h (ofFst_injective T₁ T₂ he), Or.inl (Or.inl ⟨u, v, h, rfl, rfl⟩)⟩

private def homSnd : T₂.G →g displayGraph T₁ T₂ where
  toFun := ofSnd T₁ T₂
  map_rel' {u v} h := (fromRel_adj _ _ _).2
    ⟨fun he => T₂.G.ne_of_adj h (ofSnd_injective T₁ T₂ he), Or.inl (Or.inr ⟨u, v, h, rfl, rfl⟩)⟩

/-- **The display graph is connected.** For unrooted binary phylogenetic trees $T_1$ and $T_2$
on the taxa $X$, whose leaves are labelled bijectively by $X$, the display graph $D(T_1, T_2)$
(the union of the two trees in which, for every taxon, the two leaves with that label are
identified) is connected.

Source: derived here. -/
theorem displayGraph_connected : (displayGraph T₁ T₂).Connected := by
  obtain ⟨x₀⟩ := nonempty_taxa T₁
  -- Every vertex reaches the leaf `x₀`, along a copy of one of the trees.
  have h₁ : ∀ v, (displayGraph T₁ T₂).Reachable (ofFst T₁ T₂ v) (Sum.inl x₀) := fun v => by
    rw [← ofFst_label T₁ T₂ x₀]
    exact (T₁.isTree.connected.preconnected v (T₁.label x₀)).map (homFst T₁ T₂)
  have h₂ : ∀ v, (displayGraph T₁ T₂).Reachable (ofSnd T₁ T₂ v) (Sum.inl x₀) := fun v => by
    rw [← ofSnd_label T₁ T₂ x₀]
    exact (T₂.isTree.connected.preconnected v (T₂.label x₀)).map (homSnd T₁ T₂)
  have hall : ∀ a, (displayGraph T₁ T₂).Reachable a (Sum.inl x₀) := by
    rintro (x | ⟨v, hv⟩ | ⟨v, hv⟩)
    · rw [← ofFst_label T₁ T₂ x]
      exact h₁ _
    · have : ofFst T₁ T₂ v = Sum.inr (Sum.inl ⟨v, hv⟩) := by simp [ofFst, hv]
      rw [← this]
      exact h₁ v
    · have : ofSnd T₁ T₂ v = Sum.inr (Sum.inr ⟨v, hv⟩) := by simp [ofSnd, hv]
      rw [← this]
      exact h₂ v
  have : Nonempty (X ⊕ ({v : T₁.V // T₁.G.degree v ≠ 1} ⊕ {v : T₂.V // T₂.G.degree v ≠ 1})) :=
    ⟨Sum.inl x₀⟩
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩

/-- **The two trees meet only at the leaves.** For unrooted binary phylogenetic trees $T_1$ and
$T_2$ on the taxa $X$, whose leaves are labelled bijectively by $X$, no edge of their display graph
$D(T_1, T_2)$ (the union of the two trees in which, for every taxon, the two leaves with that label
are identified) joins an internal vertex of $T_1$ to an internal vertex of $T_2$, where an
internal vertex is a vertex of degree other than $1$.

Source: derived here. -/
theorem not_displayGraph_adj_fst_snd (u : {v : T₁.V // T₁.G.degree v ≠ 1})
    (v : {v : T₂.V // T₂.G.degree v ≠ 1}) :
    ¬ (displayGraph T₁ T₂).Adj (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr v)) := by
  rw [displayGraph, fromRel_adj]
  rintro ⟨-, (⟨a, b, -, -, hb⟩ | ⟨a, b, -, ha, -⟩) | (⟨a, b, -, ha, -⟩ | ⟨a, b, -, -, hb⟩)⟩
  · split_ifs at hb
    simp at hb
  · split_ifs at ha
    simp at ha
  · split_ifs at ha
    simp at ha
  · split_ifs at hb
    simp at hb

/-! ### Reductions of pairs of trees -/

section Reductions

variable {X' : Type}

/-- **Cherry.** Two distinct taxa $x$ and $y$ form a cherry of an unrooted binary phylogenetic
tree $T$ when the leaves of $T$ labelled $x$ and $y$ have a common neighbour, their common parent.

Source: [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a
treewidth story* (Section 5.1, p. 18, the cherry reduction)][chaplick2024snakes]
(not read; unverified). -/
def IsCherry (T : UnrootedBinaryTree X) (x y : X) : Prop :=
  x ≠ y ∧ ∃ p, T.G.Adj (T.label x) p ∧ T.G.Adj (T.label y) p

/-- **Chain.** For an unrooted binary phylogenetic tree $T$ on the taxa $X$ and a natural number
$n \ge 2$, a sequence $(\ell_1, \dots, \ell_n)$ of distinct taxa is an $n$-chain of $T$ when the
parents $p_{\ell_1}, \dots, p_{\ell_n}$ of its leaves (their neighbours in $T$) form a walk in $T$,
each equal or adjacent to the next, whose elements $p_{\ell_2}, \dots, p_{\ell_{n-1}}$ are
pairwise distinct, and in which any two equal parents have only that same parent between them:
merging adjacent equal parents leaves a path in $T$. In Lean the sequence is `ℓ : Fin n → X`,
indexed from `0`.

Source: [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a
treewidth story* (Section 5.1, footnote 3, p. 18, where the first two and the last two parents may
coincide)][chaplick2024snakes] (not read; unverified). -/
def IsLeafChain (T : UnrootedBinaryTree X) {n : ℕ} (ℓ : Fin n → X) : Prop :=
  2 ≤ n ∧ Function.Injective ℓ ∧ ∃ p : Fin n → T.V, (∀ i, T.G.Adj (T.label (ℓ i)) (p i)) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → T.G.Adj (p i) (p j) ∨ p i = p j) ∧
    (∀ i j : Fin n, 0 < i.val → i.val + 1 < n → 0 < j.val → j.val + 1 < n → p i = p j → i = j) ∧
    ∀ i j k : Fin n, i ≤ k → k ≤ j → p i = p j → p k = p i

/-- **Vertices of a spanned subtree.** For an unrooted binary phylogenetic tree $T$ and a set $K$
of its vertices, the vertices of $T$ that lie on a path of $T$ between two vertices of $K$.

Source: introduced here. -/
def spanVertices (T : UnrootedBinaryTree X) (K : Set T.V) : Set T.V :=
  {v | ∃ a ∈ K, ∃ b ∈ K, ∃ q : T.G.Walk a b, q.IsPath ∧ v ∈ q.support}

/-- **Spanned subtree with its degree-two vertices suppressed.** Let $T$ and $T'$ be unrooted
binary phylogenetic trees on the taxa $X$ and $X'$, and let $\sigma$ map every taxon of $X'$ to a
vertex of $T$. Then $T'$ is the subtree of $T$ spanned by the vertices $\sigma(x')$, with its
other vertices of degree $2$ suppressed and $\sigma(x')$ becoming the leaf labelled $x'$, when
there is an injective map $\varphi$ from the vertices of $T'$ to those of $T$ such that

* $\varphi$ maps the leaf of $T'$ labelled $x'$ to $\sigma(x')$, for every taxon $x'$;
* the image of $\varphi$ consists of the vertices $\sigma(x')$ and the vertices of the spanned
  subtree (`spanVertices`) with at least three neighbours in it;
* two vertices of $T'$ are adjacent exactly when the path of $T$ between their images has positive
  length and no interior vertex in the image of $\varphi$.

Source: introduced here, for the deletion of leaves and the suppression of the vertices of
degree 2 in the reductions of [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis,
*Snakes and ladders: a treewidth story* (Section 5.1, pp. 18–19)][chaplick2024snakes]
(not read; unverified). -/
def IsSuppressedSpan (T : UnrootedBinaryTree X) (T' : UnrootedBinaryTree X') (σ : X' → T.V) :
    Prop :=
  ∃ φ : T'.V → T.V, Function.Injective φ ∧ (∀ x', φ (T'.label x') = σ x') ∧
    Set.range φ = Set.range σ ∪ {v | v ∈ spanVertices T (Set.range σ) ∧
      3 ≤ {w | T.G.Adj v w ∧ w ∈ spanVertices T (Set.range σ)}.ncard} ∧
    ∀ u v, T'.G.Adj u v ↔ ∃ q : T.G.Walk (φ u) (φ v), q.IsPath ∧ 0 < q.length ∧
      ∀ i, 0 < i → i < q.length → q.getVert i ∉ Set.range φ

/-- **Pairs of trees.** A pair of unrooted binary phylogenetic trees on the same taxa, together with
the type of the taxa.

Source: introduced here. -/
abbrev TreePair : Type 1 := Σ X : Type, UnrootedBinaryTree X × UnrootedBinaryTree X

/-- **Reduction steps.** For pairs $(T_1, T_2)$ and $(T_1', T_2')$ of unrooted binary phylogenetic
trees on the taxa $X$ and $X'$, the pair $(T_1', T_2')$ arises from $(T_1, T_2)$ by a reduction step
when it arises by one of the following.

* *Cherry reduction.* Let $\{x, y\}$ be a cherry of both trees (`IsCherry`), with common parents
  $p_1$ in $T_1$ and $p_2$ in $T_2$, let $c$ be a taxon of $X'$, and let the other taxa of $X'$
  correspond bijectively to the taxa of $X$ other than $x$ and $y$. Each $T_m'$ is the subtree of
  $T_m$ spanned by $p_m$ and the leaves of the taxa other than $x$ and $y$ (`IsSuppressedSpan`),
  with $p_m$ becoming the leaf labelled $c$: the leaves $x$ and $y$ are deleted from both trees
  and their common parent is labelled by the new taxon $c$.
* *Common chain reduction.* Let $(\ell_1, \dots, \ell_n)$ with $n \ge 5$ be a chain of both trees
  (`IsLeafChain`), and let the taxa of $X'$ correspond bijectively to the taxa of $X$ other than
  $\ell_3, \dots, \ell_{n-2}$. Each $T_m'$ is the subtree of $T_m$ spanned by the leaves of the
  remaining taxa, with its vertices of degree $2$ suppressed (`IsSuppressedSpan`): the chain is
  reduced to its four taxa $\ell_1, \ell_2, \ell_{n-1}, \ell_n$.

Source: [S. Chaplick, S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a
treewidth story* (Section 5.1, p. 18, the cherry reduction, and p. 19, the common chain reduction
to four taxa, whose taxa kept the source does not specify)][chaplick2024snakes]
(not read; unverified). -/
inductive ReductionStep : TreePair → TreePair → Prop
  /-- Delete the leaves of a common cherry and label their common parent by a new taxon. -/
  | cherry {X X' : Type} {T₁ T₂ : UnrootedBinaryTree X} {T₁' T₂' : UnrootedBinaryTree X'}
      (x y : X) (p₁ : T₁.V) (p₂ : T₂.V) (c : X')
      (e : {x' : X' // x' ≠ c} ≃ {z : X // z ≠ x ∧ z ≠ y})
      (σ₁ : X' → T₁.V) (σ₂ : X' → T₂.V) (hxy : x ≠ y)
      (hx₁ : T₁.G.Adj (T₁.label x) p₁) (hy₁ : T₁.G.Adj (T₁.label y) p₁)
      (hx₂ : T₂.G.Adj (T₂.label x) p₂) (hy₂ : T₂.G.Adj (T₂.label y) p₂)
      (hc : σ₁ c = p₁ ∧ σ₂ c = p₂)
      (hσ : ∀ x' (h : x' ≠ c), σ₁ x' = T₁.label (e ⟨x', h⟩).1 ∧ σ₂ x' = T₂.label (e ⟨x', h⟩).1)
      (h₁ : IsSuppressedSpan T₁ T₁' σ₁) (h₂ : IsSuppressedSpan T₂ T₂' σ₂) :
      ReductionStep ⟨X, T₁, T₂⟩ ⟨X', T₁', T₂'⟩
  /-- Reduce a common chain of at least five taxa to its first two and last two taxa. -/
  | chain {X X' : Type} {T₁ T₂ : UnrootedBinaryTree X} {T₁' T₂' : UnrootedBinaryTree X'} {n : ℕ}
      (ℓ : Fin n → X) (e : X' ≃ {z : X // ∀ i : Fin n, 2 ≤ i.val → i.val + 3 ≤ n → z ≠ ℓ i})
      (hn : 5 ≤ n) (hℓ₁ : IsLeafChain T₁ ℓ) (hℓ₂ : IsLeafChain T₂ ℓ)
      (h₁ : IsSuppressedSpan T₁ T₁' fun x' => T₁.label (e x').1)
      (h₂ : IsSuppressedSpan T₂ T₂' fun x' => T₂.label (e x').1) :
      ReductionStep ⟨X, T₁, T₂⟩ ⟨X', T₁', T₂'⟩

/-- **Reduced pair.** A pair $(T_1, T_2)$ of unrooted binary phylogenetic trees on the taxa $X$ is
reduced when the two trees have no common cherry (`IsCherry`) and no common chain (`IsLeafChain`)
of at least five taxa.

Source: introduced here, for applying the subtree and common chain reductions of [S. Chaplick,
S. Kelk, R. Meuwese, M. Mihalák and G. Stamoulis, *Snakes and ladders: a treewidth story*
(Section 5.1, pp. 18–19)][chaplick2024snakes] (not read; unverified) until neither applies. -/
def IsReducedPair (T₁ T₂ : UnrootedBinaryTree X) : Prop :=
  (∀ x y, ¬ (IsCherry T₁ x y ∧ IsCherry T₂ x y)) ∧
    ∀ (n : ℕ) (ℓ : Fin n → X), 5 ≤ n → ¬ (IsLeafChain T₁ ℓ ∧ IsLeafChain T₂ ℓ)

/-! ### Unfolding the definitions -/

/-- **Unfolding `IsCherry`.** For an unrooted binary phylogenetic tree $T$ on the taxa $X$, the
taxa $x$ and $y$ form a cherry of $T$ exactly when they differ and their leaves have a common
neighbour.

Source: derived here. -/
theorem isCherry_iff (T : UnrootedBinaryTree X) (x y : X) :
    IsCherry T x y ↔ x ≠ y ∧ ∃ p, T.G.Adj (T.label x) p ∧ T.G.Adj (T.label y) p :=
  Iff.rfl

/-- **Unfolding `IsLeafChain`.** For an unrooted binary phylogenetic tree $T$ on the taxa $X$, a
natural number $n$ and a sequence $\ell$ of $n$ taxa, $\ell$ is a chain of $T$ exactly when
$n \ge 2$, the taxa are distinct, and the parents $p$ of their leaves form a walk, each equal or
adjacent to the next, whose entries other than the first and the last are pairwise distinct, and
in which any two equal entries have only that same entry between them.

Source: derived here. -/
theorem isLeafChain_iff (T : UnrootedBinaryTree X) {n : ℕ} (ℓ : Fin n → X) :
    IsLeafChain T ℓ ↔ 2 ≤ n ∧ Function.Injective ℓ ∧ ∃ p : Fin n → T.V,
      (∀ i, T.G.Adj (T.label (ℓ i)) (p i)) ∧
      (∀ i j : Fin n, j.val = i.val + 1 → T.G.Adj (p i) (p j) ∨ p i = p j) ∧
      (∀ i j : Fin n, 0 < i.val → i.val + 1 < n → 0 < j.val → j.val + 1 < n → p i = p j → i = j) ∧
      ∀ i j k : Fin n, i ≤ k → k ≤ j → p i = p j → p k = p i :=
  Iff.rfl

/-- **Membership in `spanVertices`.** For an unrooted binary phylogenetic tree $T$, a set $K$ of its
vertices and a vertex $v$, $v$ lies in the subtree spanned by $K$ exactly when it lies on a path of
$T$ between two vertices of $K$.

Source: derived here. -/
theorem mem_spanVertices (T : UnrootedBinaryTree X) (K : Set T.V) (v : T.V) :
    v ∈ spanVertices T K ↔ ∃ a ∈ K, ∃ b ∈ K, ∃ q : T.G.Walk a b, q.IsPath ∧ v ∈ q.support :=
  Iff.rfl

/-- **Unfolding `IsSuppressedSpan`.** For unrooted binary phylogenetic trees $T$ and $T'$ on the
taxa $X$ and $X'$ and a map $\sigma$ from $X'$ to the vertices of $T$, `IsSuppressedSpan T T' σ`
holds exactly when some injective map $\varphi$ from the vertices of $T'$ to those of $T$ maps the
leaf labelled $x'$ to $\sigma(x')$, has as image the vertices $\sigma(x')$ together with the
vertices of the spanned subtree with at least three neighbours in it, and makes two vertices of
$T'$ adjacent exactly when the path of $T$ between their images has positive length and no
interior vertex in the image.

Source: derived here. -/
theorem isSuppressedSpan_iff (T : UnrootedBinaryTree X) (T' : UnrootedBinaryTree X')
    (σ : X' → T.V) :
    IsSuppressedSpan T T' σ ↔ ∃ φ : T'.V → T.V, Function.Injective φ ∧
      (∀ x', φ (T'.label x') = σ x') ∧
      Set.range φ = Set.range σ ∪ {v | v ∈ spanVertices T (Set.range σ) ∧
        3 ≤ {w | T.G.Adj v w ∧ w ∈ spanVertices T (Set.range σ)}.ncard} ∧
      ∀ u v, T'.G.Adj u v ↔ ∃ q : T.G.Walk (φ u) (φ v), q.IsPath ∧ 0 < q.length ∧
        ∀ i, 0 < i → i < q.length → q.getVert i ∉ Set.range φ :=
  Iff.rfl

/-- **Unfolding `IsReducedPair`.** For unrooted binary phylogenetic trees $T_1$ and $T_2$ on the
taxa $X$, the pair is reduced exactly when the two trees have no common cherry and no common chain
of at least five taxa.

Source: derived here. -/
theorem isReducedPair_iff (T₁ T₂ : UnrootedBinaryTree X) :
    IsReducedPair T₁ T₂ ↔ (∀ x y, ¬ (IsCherry T₁ x y ∧ IsCherry T₂ x y)) ∧
      ∀ (n : ℕ) (ℓ : Fin n → X), 5 ≤ n → ¬ (IsLeafChain T₁ ℓ ∧ IsLeafChain T₂ ℓ) :=
  Iff.rfl

end Reductions

end Domains.Biology.Phylogenetics.DisplayGraph
