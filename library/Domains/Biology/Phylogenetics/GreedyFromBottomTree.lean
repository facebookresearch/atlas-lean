/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CladeSizeMetaconcept
public import MathlibExt.Combinatorics.Digraph.Caterpillar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Greedy-from-the-bottom trees, caterpillars and subtree-size products

For the rooted trees `RootedTree n` with `n` leaves of the clade size metaconcept, with clade size
`cladeSize T v`, the number of leaves below `v`:

* `IsGreedyFromBottom T`: `T` is a greedy-from-the-bottom (GFB) tree, a binary tree that arises
  from the forest of its `n` one-vertex trees at the leaves by repeatedly joining two trees with
  fewest leaves. A labelling `t` of the vertices orders the joins: the leaves get `0`, each
  internal vertex is the join of its two children at step `t v`, and the vertices `w` with
  `t w < t v` whose parent, if any, has a label at least `t v` are the roots of the trees of the
  forest just before that join.
* `IsCaterpillar T`: `T` is isomorphic, by a root-preserving isomorphism, to the caterpillar digraph
  with `n` leaves.
* `subtreeSizeProduct C c q`: the product `π_c(q) = ∏_v (n_v + c)` over the clade sizes `n_v` of
  the internal vertices of a tree shape `q`, read off its clade size sequence.

## Implementation notes

The lemmas are derived here, except as credited below. `cladeSize_eq_sum_children` and
`cladeSize_eq_one` give the clade size of an internal vertex as the sum over its children, and that
of a leaf as `1`. The first rests on the private `false_of_reach_children`, that two distinct
children of a vertex have no common descendant, which has the same conclusion as the private
`children_disjoint` of `CladeSizeMetaconcept.lean`; its step `hcycle` is adapted from the private
`not_reach_sibling` of that file, and its induction on the common descendant along the unique
parents is derived here. `subtreeSizeProduct_treeShape` writes `π_c` of the shape of a tree as a
product over its internal vertices. For `c > -2` every factor is at least `2 + c > 0`
(`subtreeSizeProduct_pos`), so `log π_c` is the clade size metaconcept of `x ↦ log (x + c)`
(`log_subtreeSizeProduct`), and for `g` strictly increasing on the positive reals, `g ∘ π_c` orders
tree shapes exactly as that metaconcept does (`subtreeSizeProduct_le_iff`,
`subtreeSizeProduct_lt_iff`).

`IsCaterpillar` uses the caterpillar digraph. The source defines the caterpillar with `n` leaves as
the binary tree on `n` leaves that is a single vertex or has exactly one cherry (Section 2, p. 3);
its proof of Theorem 4.3 (p. 10) describes a caterpillar with at least two leaves through the path
from the parent of its cherry up to its root, each further vertex of which has a leaf child, which
is the shape of the caterpillar digraph. That the two descriptions agree is not proved here.

## References

* [S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
  (Section 2, pp. 2–4; Section 4.1, p. 5; proof of Theorem 4.3, p. 10)][cleary2025gfb]
-/

@[expose] public section

open scoped BigOperators

namespace Domains.Biology.Phylogenetics.GreedyFromBottomTree

open WantedExt.Biology.CladeSizeMetaconceptWanted

/-- **Greedy-from-the-bottom tree.** A rooted tree $T$ with $n$ leaves is a *greedy-from-the-bottom
(GFB) tree* when every internal vertex of $T$ has exactly two children and the vertices of $T$
carry natural-number labels $t$ such that every leaf has label $0$, distinct internal vertices have
distinct labels, every arc $u \to v$ from a parent $u$ to its child $v$ has $t(v) < t(u)$, and
$n_c \le n_w$ whenever $c$ is a child of a vertex $v$ and $w$ is a vertex that is not a child of
$v$, has $t(w) < t(v)$, and has no parent with label less than $t(v)$. Here $n_x$ is the number of
leaves below the vertex $x$, $x$ included.

Source: [S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
(Section 2, p. 3)][cleary2025gfb], which builds the GFB tree with $n$ leaves from a forest of $n$
one-vertex trees, merging two trees of least size at each step until one tree remains. -/
def IsGreedyFromBottom {n : ℕ} (T : RootedTree n) : Prop :=
  IsBinary T ∧ ∃ t : Fin T.vertexCount → ℕ,
    (∀ v, (∀ w, ¬ T.graph.Adj v w) → t v = 0) ∧
    Set.InjOn t ↑(internalVertices T) ∧
    (∀ u v, T.graph.Adj u v → t v < t u) ∧
    ∀ v c w, T.graph.Adj v c → t w < t v → (∀ p, T.graph.Adj p w → t v ≤ t p) →
      ¬ T.graph.Adj v w → cladeSize T c ≤ cladeSize T w

/-- **Caterpillar tree.** A rooted tree $T$ with $n$ leaves is a *caterpillar* when some bijection
from its vertices onto $\{0, 1, \dots, 2n - 2\}$ maps its root to $0$ and maps its arcs exactly onto
the arcs of the caterpillar digraph with $n$ leaves. In that digraph the vertices $0, \dots, n - 2$
form a path from the root $0$, each vertex $u \le n - 2$ has the leaf child $n - 1 + u$, and the
vertex $n - 2$ also has the leaf child $2n - 2$; for $n = 1$ it is a single vertex.

Source: [S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
(Section 2, p. 3)][cleary2025gfb], where the caterpillar with $n$ leaves is the binary tree on
$n$ leaves that is a single vertex or has exactly one cherry. -/
def IsCaterpillar {n : ℕ} (T : RootedTree n) : Prop :=
  ∃ e : Fin T.vertexCount ≃ Fin (2 * n - 1), (e T.root : ℕ) = 0 ∧
    ∀ u v, T.graph.Adj u v ↔ (Digraph.caterpillar n).Adj (e u) (e v)

/-- **Subtree-size product.** Let $C$ be a clade size metaconcept for $n$ leaves, which records for
every tree shape with $n$ leaves its clade size sequence: the numbers $n_v$ of leaves below the
internal vertices $v$ of the trees of that shape, in ascending order and with multiplicity. For a
real number $c$ and a tree shape $T$ with $n$ leaves, $\pi_c(T) = \prod_x (x + c)$, the product over
the entries $x$ of the clade size sequence of $T$; an empty product is $1$.

Source: [S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
(Section 4.1, p. 5)][cleary2025gfb], which defines this product for rooted binary trees and
$c > -2$. -/
def subtreeSizeProduct {n : ℕ} (C : CladeSizeMetaconcept n) (c : ℝ) (q : TreeShape n) : ℝ :=
  ((C.sequence q).map fun x : RealGeTwo => x.val + c).prod

section CladeSize

variable {n : ℕ} (T : RootedTree n)

-- Two distinct children of a vertex of a rooted tree have no common descendant. Induction on the
-- descendant along the well-founded parent relation: the last arcs of the two paths into it come
-- from its unique parent, unless it is one of the two children, which the other child would then
-- reach through their common parent, closing a directed cycle.
-- Same conclusion as the private `children_disjoint` of `CladeSizeMetaconcept.lean`, with
-- `[Finite V]` added for the induction; the step `hcycle` is adapted from its private
-- `not_reach_sibling`.
private theorem false_of_reach_children {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (hG : G.IsRootedTree r) {v c₁ c₂ : V} (h₁ : G.Adj v c₁) (h₂ : G.Adj v c₂) (hne : c₁ ≠ c₂)
    (x : V) : Relation.ReflTransGen G.Adj c₁ x → Relation.ReflTransGen G.Adj c₂ x → False := by
  -- A child reached from the other child closes a cycle through the parent `v`.
  have hcycle : ∀ {a b : V}, G.Adj v a → G.Adj v b → a ≠ b →
      Relation.ReflTransGen G.Adj b a → False := by
    intro a b ha hb hab hba
    rcases hba.cases_tail with h | ⟨p, hbp, hpa⟩
    · exact hab h
    · have ha_ne : a ≠ r := fun e => hG.2.1 v (e ▸ ha)
      obtain ⟨u, -, hu⟩ := hG.2.2.1 a ha_ne
      have hpv : p = v := (hu p hpa).trans (hu v ha).symm
      subst hpv
      exact hG.1 p (Relation.TransGen.head' hb hbp)
  induction x using (Digraph.isAcyclic_iff_wellFounded.1 hG.1).induction with
  | _ x ih =>
    intro hx₁ hx₂
    rcases hx₁.cases_tail with e₁ | ⟨p₁, hp₁, hpx₁⟩
    · subst e₁
      exact hcycle h₁ h₂ hne hx₂
    rcases hx₂.cases_tail with e₂ | ⟨p₂, hp₂, hpx₂⟩
    · subst e₂
      exact hcycle h₂ h₁ hne.symm hx₁
    have hx_ne : x ≠ r := fun e => hG.2.1 p₁ (e ▸ hpx₁)
    obtain ⟨u, -, hu⟩ := hG.2.2.1 x hx_ne
    have hp : p₂ = p₁ := (hu p₂ hpx₂).trans (hu p₁ hpx₁).symm
    subst hp
    exact ih p₂ hpx₁ hp₁ hp₂

open Classical in
-- **Clade sizes of internal vertices.** The clade size of an internal vertex is the sum of the
-- clade sizes of its children: the leaves below it are the leaves below its children, and two
-- children have no leaf below both.
theorem cladeSize_eq_sum_children {v : Fin T.vertexCount} (hv : v ∈ internalVertices T) :
    cladeSize T v = ∑ c ∈ children T.graph v, cladeSize T c := by
  have hvl : v ∉ T.graph.leaves := (Finset.mem_sdiff.1 hv).2
  have hset : T.graph.leaves.filter (Relation.ReflTransGen T.graph.Adj v) =
      (children T.graph v).biUnion
        (fun c => T.graph.leaves.filter (Relation.ReflTransGen T.graph.Adj c)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion, children, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, hvl'⟩
      rcases hvl'.cases_head with e | ⟨c, hvc, hcl⟩
      · subst e
        exact absurd hl hvl
      · exact ⟨c, hvc, hl, hcl⟩
    · rintro ⟨c, hvc, hl, hcl⟩
      exact ⟨hl, Relation.ReflTransGen.head hvc hcl⟩
  unfold cladeSize
  rw [hset, Finset.card_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  have hvc₁ : T.graph.Adj v c₁ := (Finset.mem_filter.1 hc₁).2
  have hvc₂ : T.graph.Adj v c₂ := (Finset.mem_filter.1 hc₂).2
  exact false_of_reach_children T.isRootedTree hvc₁ hvc₂ hne l
    (Finset.mem_filter.1 hl₁).2 (Finset.mem_filter.1 hl₂).2

open Classical in
-- **Clade sizes of leaves.** A vertex that is not internal, a leaf, has clade size `1`: the only
-- leaf below it is itself.
theorem cladeSize_eq_one {v : Fin T.vertexCount} (hv : v ∉ internalVertices T) :
    cladeSize T v = 1 := by
  have hvl : v ∈ T.graph.leaves := by
    by_contra h
    exact hv (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, h⟩)
  have hset : T.graph.leaves.filter (Relation.ReflTransGen T.graph.Adj v) = {v} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hvl'⟩
      rcases hvl'.cases_head with e | ⟨w, hvw, -⟩
      · exact e.symm
      · exact absurd hvw (Digraph.mem_leaves.1 hvl w)
    · rintro rfl
      exact ⟨hvl, Relation.ReflTransGen.refl⟩
  unfold cladeSize
  rw [hset, Finset.card_singleton]

end CladeSize

section Product

variable {n : ℕ} (C : CladeSizeMetaconcept n)

-- `π_c` of the shape of a tree is the product of `n_v + c` over its internal vertices.
theorem subtreeSizeProduct_treeShape (c : ℝ) (T : RootedTree n) :
    subtreeSizeProduct C c (treeShape T) =
      ∏ v ∈ internalVertices T, ((cladeSize T v : ℝ) + c) := by
  rw [subtreeSizeProduct, ← Multiset.prod_coe, ← Multiset.map_coe, C.sequence_multiset T,
    Multiset.map_map, ← Finset.prod_attach (internalVertices T), Finset.prod_eq_multiset_prod]
  rfl

-- For `c > -2`, every factor of `π_c` is at least `2 + c > 0`.
theorem subtreeSizeProduct_pos {c : ℝ} (hc : -2 < c) (q : TreeShape n) :
    0 < subtreeSizeProduct C c q := by
  apply List.prod_pos
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  have := y.property
  linarith

-- For `c > -2`, `log π_c` is the clade size metaconcept of `x ↦ log (x + c)`.
theorem log_subtreeSizeProduct {c : ℝ} (hc : -2 < c) (q : TreeShape n) :
    Real.log (subtreeSizeProduct C c q) = C.statistic (fun x => Real.log (x + c)) q := by
  rw [C.statistic_sequence, subtreeSizeProduct, Real.log_list_prod, List.map_map]
  · rfl
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    have := y.property
    exact ne_of_gt (by linarith)

-- For `c > -2` and `g` strictly increasing on the positive reals, `g ∘ π_c` orders tree shapes as
-- the clade size metaconcept of `x ↦ log (x + c)` does.
theorem subtreeSizeProduct_le_iff {c : ℝ} (hc : -2 < c) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0)) (q q' : TreeShape n) :
    g (subtreeSizeProduct C c q) ≤ g (subtreeSizeProduct C c q') ↔
      C.statistic (fun x => Real.log (x + c)) q ≤ C.statistic (fun x => Real.log (x + c)) q' := by
  rw [hg.le_iff_le (subtreeSizeProduct_pos C hc q) (subtreeSizeProduct_pos C hc q'),
    ← log_subtreeSizeProduct C hc, ← log_subtreeSizeProduct C hc,
    Real.log_le_log_iff (subtreeSizeProduct_pos C hc q) (subtreeSizeProduct_pos C hc q')]

-- The strict form of `subtreeSizeProduct_le_iff`.
theorem subtreeSizeProduct_lt_iff {c : ℝ} (hc : -2 < c) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0)) (q q' : TreeShape n) :
    g (subtreeSizeProduct C c q) < g (subtreeSizeProduct C c q') ↔
      C.statistic (fun x => Real.log (x + c)) q < C.statistic (fun x => Real.log (x + c)) q' := by
  rw [hg.lt_iff_lt (subtreeSizeProduct_pos C hc q) (subtreeSizeProduct_pos C hc q'),
    ← log_subtreeSizeProduct C hc, ← log_subtreeSizeProduct C hc,
    Real.log_lt_log_iff (subtreeSizeProduct_pos C hc q) (subtreeSizeProduct_pos C hc q')]

end Product

end Domains.Biology.Phylogenetics.GreedyFromBottomTree
