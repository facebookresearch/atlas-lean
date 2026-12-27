/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
public import Domains.Biology.Phylogenetics.CommunityDistance
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Minimum-variance rooting: local minimum-variance roots are balance points

Every point of an unrooted tree with positive edge lengths defines a rooting at that point. The
minimum-variance (MV) rooting chooses the point minimizing the variance of the root-to-tip
distances. This module proves that the local minima of this variance are exactly the balance points,
that local minima exist and the global one is among them, that in an ultrametric tree the true root
is the only balance point, that on each edge the variance is a quadratic polynomial with at most
one local minimum inside the edge, and that the three traversals of the MinVar rooting algorithm
find a global minimum.

## Encoding

The tree is a `SimpleGraph` tree on a finite type of vertices, with an edge length function that is
positive on edges and a bijection from the leaf set onto the vertices of degree one
(`MetricTree`). A point is a triple of an edge, oriented from `a` to `b`, and a distance from `a`
(`Point`); a vertex and a point inside an edge have several such descriptions, all at the same
distance from every vertex (`MetricTree.Same`), and every definition depends only on these
distances. Directions at a point and the edges containing it are expressed in the same way
(`MetricTree.IsDirection`, `MetricTree.ContainsPoint`), so that a vertex has a direction along each
of its edges. The path length between two vertices is the tree path cost
`WantedExt.Biology.CommunityDistanceWanted.cost`, the leaves beyond an edge are
`Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side`, and means are Mathlib's `Finset.expect`.

## Main results

* `MetricTree.isLocalMV_iff_isBalanced`: local minimum-variance points are the balance points.
* `MetricTree.exists_isLocalMV_and_isLocalMV_of_isGlobalMV`: a local minimum-variance point exists,
  and every global one is local.
* `MetricTree.isBalanced_iff_same_of_ultrametric`,
  `MetricTree.isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric`: in a tree that is ultrametric when
  rooted at a point, that point is the unique balance point and the unique local and global
  minimum-variance point.
* `MetricTree.var_eq_quadratic`, `MetricTree.abs_beta_lt_one`, `MetricTree.sumAll_adj`,
  `MetricTree.pos_eq_of_isLocalMV`: the variance on an edge, the bound $|\beta| < 1$ on its
  coefficient, the update of sums of distances along an edge, and the position of a local
  minimum-variance point inside an edge.
* `MetricTree.minVarRoot_isGlobalMV`: the three traversals of the MinVar rooting algorithm
(`MetricTree.cladeSize`, `MetricTree.sumBelow`, `MetricTree.rootDist`, `MetricTree.sumToTips`,
`MetricTree.varTop`, `MetricTree.optimalPosition`, `MetricTree.edgeMinVar`) find a global
minimum-variance point; its input and output in the unit-cost real RAM are `MetricTree.minVarInput`
and `MetricTree.MinVarOutputs`.
* `MetricTree.local_minimum_variance_roots_are_balance_points`: all of the above.

The running time of the algorithm is stated in
`WantedExt.Biology.Phylogenetics.MinimumVarianceRootingWanted`.

## References

* [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
  implications for species tree reconstruction* (Materials and methods)][mai2017minimum].
-/

public section

open scoped BigOperators

open Domains.Biology.Phylogenetics.CommunityDistance (cost_self cost_comm)

namespace Domains.Biology.Phylogenetics.MinimumVarianceRooting

/-- **Tree with edge lengths.** An unrooted tree with positive edge lengths and leaf set $L$ is a
finite tree $G$ on a set of vertices with a length $w_e > 0$ for each edge $e$, whose leaves (the
vertices of degree one) are labelled one-to-one by the elements of $L$. Vertices of any other degree
are allowed, degree two included.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
structure MetricTree (L : Type) where
  /-- The vertices. -/
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  /-- The tree. -/
  G : SimpleGraph V
  [instDecRel : DecidableRel G.Adj]
  isTree : G.IsTree
  /-- The edge lengths. -/
  len : Sym2 V → ℝ
  len_pos : ∀ e ∈ G.edgeSet, 0 < len e
  /-- The leaf labelling. -/
  leaf : L ≃ {v // G.degree v = 1}

attribute [instance] MetricTree.instFintype MetricTree.instDecEq MetricTree.instDecRel

-- The leaves on the side of `d` of an edge `{c, d}`: those still joined to `d` once the edge is
-- deleted (`Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side`).
local notation "leafSide " T:max c:max d:max =>
  Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side (MetricTree.G T)
    (fun i => Subtype.val (MetricTree.leaf T i)) d c

-- The path length between two vertices: the sum of the edge lengths along the unique path
-- (`WantedExt.Biology.CommunityDistanceWanted.cost`).
local notation "vdist " T:max z:max v:max =>
  WantedExt.Biology.CommunityDistanceWanted.cost (MetricTree.G T) (MetricTree.isTree T)
    (MetricTree.len T) z v

namespace MetricTree

variable {L : Type} (T : MetricTree L)

/-- **Path lengths are walk sums along a path.** For vertices $z$ and $v$ of a tree with edge
lengths and the path from $z$ to $v$, the path length $d(z, v)$ is the sum of the lengths of the
edges of the path.

Source: derived here. -/
lemma vdist_eq {z v : T.V} (P : T.G.Walk z v) (hP : P.IsPath) :
    vdist T z v = (P.edges.map T.len).sum := by
  classical
  unfold WantedExt.Biology.CommunityDistanceWanted.cost
  split_ifs with h
  · subst h
    obtain rfl := (T.isTree.existsUnique_path z z).unique hP SimpleGraph.Walk.IsPath.nil
    simp
  · rw [(T.isTree.existsUnique_path z v).unique
      (T.isTree.existsUnique_path z v).exists.choose_spec hP]

private lemma walkLength_nonneg {u v : T.V} (P : T.G.Walk u v) :
    0 ≤ (P.edges.map T.len).sum :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (T.len_pos e (P.edges_subset_edgeSet he)).le

lemma vdist_nonneg (z v : T.V) : 0 ≤ vdist T z v := by
  obtain ⟨P, hP, -⟩ := T.isTree.existsUnique_path z v
  rw [T.vdist_eq P hP]
  exact T.walkLength_nonneg P

lemma vdist_adj {a b : T.V} (hab : T.G.Adj a b) : vdist T a b = T.len s(a, b) := by
  have hP : (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne]
  rw [T.vdist_eq _ hP]
  simp

lemma len_pos_of_adj {a b : T.V} (hab : T.G.Adj a b) : 0 < T.len s(a, b) :=
  T.len_pos _ hab

/- The unique path between two vertices has the graph distance as its length. -/
private lemma length_eq_dist {z v : T.V} (P : T.G.Walk z v) (hP : P.IsPath) :
    P.length = T.G.dist z v := by
  obtain ⟨W, hW⟩ := T.isTree.connected.exists_walk_length_eq_dist z v
  have hB := (T.isTree.existsUnique_path z v).unique hP W.bypass_isPath
  refine le_antisymm ?_ (SimpleGraph.dist_le P)
  rw [hB, ← hW]
  exact W.length_bypass_le_length

/- **Crossing an edge.** If a vertex `z` is closer, in the graph distance, to `d` than to its
neighbour `c`, then the path from `z` to `c` runs through `d`. -/
private lemma vdist_eq_add_of_dist_lt {c d z : T.V} (hcd : T.G.Adj c d)
    (h : T.G.dist z d < T.G.dist z c) : vdist T z c = vdist T z d + T.len s(c, d) := by
  obtain ⟨P, hP, -⟩ := T.isTree.existsUnique_path z d
  have hc : c ∉ P.support := by
    intro hc
    have hspec := P.take_spec hc
    have hlen : (P.takeUntil c hc).length + (P.dropUntil c hc).length = P.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hdrop : (P.dropUntil c hc).length ≠ 0 := by
      intro h0
      exact hcd.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    have h1 := SimpleGraph.dist_le (P.takeUntil c hc)
    have h2 := T.length_eq_dist P hP
    omega
  have hQ := hP.concat hc hcd.symm
  rw [T.vdist_eq _ hQ, T.vdist_eq P hP]
  simp [SimpleGraph.Walk.edges_concat, Sym2.eq_swap]

/- **The two ends of an edge.** For adjacent vertices `c` and `d` and every vertex `z`, the path
from `z` to one of them runs through the other. -/
private lemma vdist_adj_cases {c d : T.V} (hcd : T.G.Adj c d) (z : T.V) :
    (T.G.dist z d < T.G.dist z c ∧ vdist T z c = vdist T z d + T.len s(c, d)) ∨
      (T.G.dist z c < T.G.dist z d ∧ vdist T z d = vdist T z c + T.len s(c, d)) := by
  rcases T.isTree.dist_eq_dist_add_one_of_adj z hcd with h | h
  · left
    exact ⟨by omega, T.vdist_eq_add_of_dist_lt hcd (by omega)⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [T.vdist_eq_add_of_dist_lt hcd.symm (by omega), Sym2.eq_swap]

private lemma vdist_le_add_of_adj {c d : T.V} (hcd : T.G.Adj c d) (z : T.V) :
    vdist T z c ≤ vdist T z d + T.len s(c, d) := by
  rcases T.vdist_adj_cases hcd z with ⟨-, h⟩ | ⟨-, h⟩
  · exact h.le
  · have := T.len_pos_of_adj hcd
    linarith

/- Adjacent vertices are at graph distances from any vertex that differ by one. -/
private lemma dist_cases {v w : T.V} (hvw : T.G.Adj v w) (u : T.V) :
    T.G.dist v u = T.G.dist w u + 1 ∨ T.G.dist w u = T.G.dist v u + 1 := by
  have h := T.isTree.dist_eq_dist_add_one_of_adj u hvw
  rwa [SimpleGraph.dist_comm (u := u) (v := v), SimpleGraph.dist_comm (u := u) (v := w)] at h

/- **One neighbour points to a target.** In a tree, at most one neighbour of a vertex `w` is one
step closer to a vertex `z` than `w` is. -/
private lemma eq_of_dist_add_one {w z y₁ y₂ : T.V} (h₁ : T.G.Adj w y₁) (h₂ : T.G.Adj w y₂)
    (hd₁ : T.G.dist y₁ z + 1 = T.G.dist w z) (hd₂ : T.G.dist y₂ z + 1 = T.G.dist w z) :
    y₁ = y₂ := by
  have key : ∀ {y : T.V} (hy : T.G.Adj w y), T.G.dist y z + 1 = T.G.dist w z →
      ∃ P : T.G.Walk y z, (SimpleGraph.Walk.cons hy P).IsPath := by
    intro y hy hd
    obtain ⟨P, hP, -⟩ := T.isTree.existsUnique_path y z
    refine ⟨P, (SimpleGraph.Walk.cons_isPath_iff hy P).mpr ⟨hP, fun hw ↦ ?_⟩⟩
    have hspec := P.take_spec hw
    have hlen : (P.takeUntil w hw).length + (P.dropUntil w hw).length = P.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have htake : (P.takeUntil w hw).length ≠ 0 := by
      intro h0
      exact hy.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    have h1 := SimpleGraph.dist_le (P.dropUntil w hw)
    have h2 := T.length_eq_dist P hP
    omega
  obtain ⟨P₁, hP₁⟩ := key h₁ hd₁
  obtain ⟨P₂, hP₂⟩ := key h₂ hd₂
  have heq := (T.isTree.existsUnique_path w z).unique hP₁ hP₂
  have := congrArg (fun W : T.G.Walk w z ↦ W.getVert 1) heq
  simpa using this

section Sides

variable [Fintype L]

/- Membership in the side of an edge, in graph distances. -/
private lemma mem_side {c d : T.V} (hcd : T.G.Adj c d) {i : L} :
    i ∈ leafSide T c d ↔ T.G.dist (T.leaf i).1 d < T.G.dist (T.leaf i).1 c := by
  classical
  simp only [Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Cslib.Bioinformatics.Phylogenetics.TreeBridge.reachable_deleteEdges_iff_dist_lt
    T.isTree hcd.symm _

/-- **Each side of an edge holds a leaf.** For every edge $\{c, d\}$ of a tree with edge lengths,
whatever the degrees of its vertices, some leaf is still joined to $d$ once the edge is deleted.

Source: derived here. -/
lemma side_nonempty {c d : T.V} (hcd : T.G.Adj c d) : (leafSide T c d).Nonempty := by
  classical
  let S : Finset T.V := Finset.univ.filter fun z ↦ T.G.dist z d < T.G.dist z c
  have hdS : d ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self]
    exact SimpleGraph.Connected.pos_dist_of_ne T.isTree.connected hcd.ne.symm
  obtain ⟨z, hzS, hmax⟩ := S.exists_max_image (fun z ↦ T.G.dist z c) ⟨d, hdS⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS hmax
  have hzc : z ≠ c := fun h ↦ by subst h; simp at hzS
  -- every neighbour of `z` is one step closer to `c`
  have hnb : ∀ y, T.G.Adj z y → T.G.dist y c + 1 = T.G.dist z c := by
    intro y hy
    rcases T.dist_cases hy c with h | h
    · omega
    · exfalso
      have hyd := T.dist_cases hy d
      have := hmax y (by omega)
      omega
  obtain ⟨y₀, hy₀, -⟩ := SimpleGraph.exists_parent T.isTree.connected hzc
  have hdeg : T.G.degree z = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨y₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa using hy₀, fun y hy ↦ ?_⟩⟩
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact T.eq_of_dist_add_one hy hy₀ (hnb y hy) (hnb y₀ hy₀)
  refine ⟨T.leaf.symm ⟨z, hdeg⟩, ?_⟩
  rw [T.mem_side hcd]
  simpa using hzS

/- **The sides at a vertex.** A leaf other than a vertex `w` lies on the side of exactly one
neighbour of `w`. -/
private lemma existsUnique_mem_side {w : T.V} {i : L} (hi : (T.leaf i).1 ≠ w) :
    ∃! c, T.G.Adj w c ∧ i ∈ leafSide T w c := by
  obtain ⟨c, hc, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hi.symm
  rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := (T.leaf i).1)] at hd
  refine ⟨c, ⟨hc, ?_⟩, fun c' ⟨hc', hi'⟩ ↦ ?_⟩
  · rw [T.mem_side hc, SimpleGraph.dist_comm (u := (T.leaf i).1) (v := c),
      SimpleGraph.dist_comm (u := (T.leaf i).1) (v := w)]
    omega
  · rw [T.mem_side hc', SimpleGraph.dist_comm (u := (T.leaf i).1) (v := c'),
      SimpleGraph.dist_comm (u := (T.leaf i).1) (v := w)] at hi'
    have h := T.dist_cases hc' (T.leaf i).1
    exact T.eq_of_dist_add_one hc' hc (by omega) hd

end Sides

/-! ### Points of the tree -/

/-- **Distance from a vertex to a point on an edge.** For a vertex $z$ of a tree with edge lengths
and the point at distance $s$ from $c$ on the edge from $c$ to $c'$ of length $w$, the distance is
$\min(d(z, c) + s,\ d(z, c') + w - s)$, the shorter of the routes through $c$ and through $c'$,
where $d$ is the path length between vertices.

Source: derived here. -/
noncomputable def toPoint (z c d : T.V) (s : ℝ) : ℝ :=
  min (vdist T z c + s) (vdist T z d + (T.len s(c, d) - s))

/-- **Unfolding the distance to a point on an edge.** For a vertex $z$ of a tree with edge lengths
and the point at distance $s$ from $c$ on the edge from $c$ to $c'$ of length $w$, the distance is
$\min(d(z, c) + s,\ d(z, c') + w - s)$, where $d$ is the path length between vertices.

Source: derived here. -/
lemma toPoint_def (z c d : T.V) (s : ℝ) :
    T.toPoint z c d s = min (vdist T z c + s) (vdist T z d + (T.len s(c, d) - s)) :=
  (rfl)

private lemma toPoint_eq_sub {c d z : T.V} (hcd : T.G.Adj c d) (h : T.G.dist z d < T.G.dist z c)
    {s : ℝ} (hs : 0 ≤ s) : T.toPoint z c d s = vdist T z c - s := by
  have := T.vdist_eq_add_of_dist_lt hcd h
  unfold toPoint
  rw [min_eq_right (by linarith)]
  linarith

private lemma toPoint_eq_add {c d z : T.V} (hcd : T.G.Adj c d) (h : T.G.dist z c < T.G.dist z d)
    {s : ℝ} (hs : s ≤ T.len s(c, d)) : T.toPoint z c d s = vdist T z c + s := by
  have := T.vdist_eq_add_of_dist_lt hcd.symm h
  rw [Sym2.eq_swap] at this
  unfold toPoint
  rw [min_eq_left (by linarith)]

lemma toPoint_zero {c d : T.V} (hcd : T.G.Adj c d) (z : T.V) :
    T.toPoint z c d 0 = vdist T z c := by
  unfold toPoint
  rw [min_eq_left (by have := T.vdist_le_add_of_adj hcd z; linarith)]
  ring

lemma toPoint_len {c d : T.V} (hcd : T.G.Adj c d) (z : T.V) :
    T.toPoint z c d (T.len s(c, d)) = vdist T z d := by
  unfold toPoint
  rw [min_eq_right (by
    have := T.vdist_le_add_of_adj hcd.symm z
    rw [Sym2.eq_swap] at this
    linarith)]
  ring

private lemma toPoint_swap (z c d : T.V) (s : ℝ) :
    T.toPoint z d c (T.len s(c, d) - s) = T.toPoint z c d s := by
  unfold toPoint
  rw [Sym2.eq_swap (a := d), min_comm]
  ring_nf

end MetricTree

/-- **Point of a tree.** A point of a tree with edge lengths lies on an edge $\{a, b\}$ of length
$w$ at a distance $x$ from $a$ with $0 \le x \le w$; the ends $x = 0$ and $x = w$ are the vertices
$a$ and $b$. Every point defines a rooting of the tree, at that point. A vertex, and a point
inside an edge, have several such descriptions.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
structure Point {L : Type} (T : MetricTree L) where
  /-- One end of the edge. -/
  a : T.V
  /-- The other end of the edge. -/
  b : T.V
  adj : T.G.Adj a b
  /-- The distance from `a`. -/
  pos : ℝ
  pos_nonneg : 0 ≤ pos
  pos_le : pos ≤ T.len s(a, b)

/- The variance of finitely many real numbers, normalized by their number. -/
private noncomputable def varOf {L : Type} [Fintype L] (f : L → ℝ) : ℝ :=
  𝔼 i, (f i - 𝔼 j, f j) ^ 2

namespace MetricTree

variable {L : Type} (T : MetricTree L)

/-- **Distance from a vertex to a point.** For a vertex $z$ and a point $p$ of a tree with edge
lengths, $d(z, p)$ is the length of the path from $z$ to $p$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def dist (z : T.V) (p : Point T) : ℝ := T.toPoint z p.a p.b p.pos

/-- **Unfolding the distance from a vertex to a point.** For a vertex $z$ of a tree with edge
lengths and a point $p$ at distance $x$ from $a$ on the edge from $a$ to $b$, the distance $d(z, p)$
is the distance from $z$ to the point at distance $x$ from $a$ on that edge (`toPoint`).

Source: derived here. -/
lemma dist_def (z : T.V) (p : Point T) : T.dist z p = T.toPoint z p.a p.b p.pos :=
  (rfl)

/-- **The same point.** Two points of a tree with edge lengths are the same point when they are at
the same distance from every vertex.

Source: derived here. -/
def Same (p q : Point T) : Prop := ∀ z, T.dist z p = T.dist z q

/-- **Unfolding the same point.** Two points $p$ and $q$ of a tree with edge lengths are the same
point exactly when $d(z, p) = d(z, q)$ for every vertex $z$.

Source: derived here. -/
lemma same_iff {p q : Point T} : T.Same p q ↔ ∀ z, T.dist z p = T.dist z q :=
  Iff.rfl

/-- **Leaf distances.** For a point $p$ of a tree with edge lengths and leaf set $L$ and a leaf
$i \in L$, $d_i(p)$ is the length of the path from $i$ to $p$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def leafDist (p : Point T) (i : L) : ℝ := T.dist (T.leaf i).1 p

/-- **Unfolding leaf distances.** For a point $p$ of a tree with edge lengths and a leaf $i$, the
leaf distance $d_i(p)$ is the distance from the vertex of $i$ to $p$.

Source: derived here. -/
lemma leafDist_def (p : Point T) (i : L) : T.leafDist p i = T.dist (T.leaf i).1 p :=
  (rfl)

variable [Fintype L]

/-- **Mean root-to-tip distance.** For a point $p$ of a tree with edge lengths and $n$ leaves,
$\operatorname{mean}(p) = \frac{1}{n}\sum_{i \in L} d_i(p)$, where $d_i(p)$ is the path length from
leaf $i$ to $p$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def mean (p : Point T) : ℝ := 𝔼 i, T.leafDist p i

/-- **Unfolding the mean.** For a point $p$ of a tree with edge lengths and leaf set $L$,
$\operatorname{mean}(p)$ is the mean of the leaf distances $d_i(p)$ over $i \in L$.

Source: derived here. -/
lemma mean_def (p : Point T) : T.mean p = 𝔼 i, T.leafDist p i :=
  (rfl)

/-- **Variance of root-to-tip distances.** For a point $p$ of a tree with edge lengths and $n$
leaves, $\operatorname{var}(p) = \frac{1}{n}\sum_{i \in L} (d_i(p) - \operatorname{mean}(p))^2$,
where $d_i(p)$ is the path length from leaf $i$ to $p$ and $\operatorname{mean}(p)$ their mean.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def var (p : Point T) : ℝ := 𝔼 i, (T.leafDist p i - T.mean p) ^ 2

/-- **Unfolding the variance.** For a point $p$ of a tree with edge lengths and leaf set $L$,
$\operatorname{var}(p)$ is the mean over $i \in L$ of $(d_i(p) - \operatorname{mean}(p))^2$.

Source: derived here. -/
lemma var_def (p : Point T) : T.var p = 𝔼 i, (T.leafDist p i - T.mean p) ^ 2 :=
  (rfl)

end MetricTree

/-! ### The variance under a shift -/

section Algebra

variable {L : Type} [Fintype L]

private lemma varOf_eq (f : L → ℝ) (hn : (Fintype.card L : ℝ) ≠ 0) :
    varOf f = (∑ i, f i ^ 2) / Fintype.card L - ((∑ i, f i) / Fintype.card L) ^ 2 := by
  unfold varOf
  simp only [Fintype.expect_eq_sum_div_card]
  set n : ℝ := (Fintype.card L : ℝ)
  have h : ∑ i, (f i - (∑ j, f j) / n) ^ 2 =
      ∑ i, f i ^ 2 - 2 * ((∑ j, f j) / n) * ∑ i, f i + n * ((∑ j, f j) / n) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h]
  field_simp
  ring

/- **The variance after moving along an edge.** If the values in `S` decrease by `t` and the
others increase by `t`, the variance changes by a quadratic polynomial in `t`. -/
private lemma varOf_shift [DecidableEq L] (f : L → ℝ) (S : Finset L) (t : ℝ)
    (hn : (Fintype.card L : ℝ) ≠ 0) :
    varOf (fun i ↦ if i ∈ S then f i - t else f i + t) =
      varOf f + (2 * ((∑ i ∈ Sᶜ, f i) - ∑ i ∈ S, f i) / Fintype.card L -
        2 * (∑ i, f i) * (Fintype.card L - 2 * S.card) / (Fintype.card L) ^ 2) * t +
        (1 - ((Fintype.card L - 2 * S.card) / Fintype.card L) ^ 2) * t ^ 2 := by
  rw [varOf_eq _ hn, varOf_eq _ hn]
  set n : ℝ := (Fintype.card L : ℝ)
  have hS : ((Sᶜ).card : ℝ) = n - S.card := by
    rw [Finset.card_compl]
    have := S.card_le_univ
    push_cast [this]
    ring
  have h1 : ∑ i, (if i ∈ S then f i - t else f i + t) =
      (∑ i ∈ S, f i) - S.card * t + ((∑ i ∈ Sᶜ, f i) + (Sᶜ).card * t) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · have h : ∀ i ∈ S, (if i ∈ S then f i - t else f i + t) = f i - t := fun i hi ↦ by simp [hi]
      rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
      simp
    · have h : ∀ i ∈ Sᶜ, (if i ∈ S then f i - t else f i + t) = f i + t := fun i hi ↦ by
        simp [Finset.mem_compl.mp hi]
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
      simp
  have h2 : ∑ i, (if i ∈ S then f i - t else f i + t) ^ 2 =
      (∑ i ∈ S, f i ^ 2) - 2 * t * (∑ i ∈ S, f i) + S.card * t ^ 2 +
        ((∑ i ∈ Sᶜ, f i ^ 2) + 2 * t * (∑ i ∈ Sᶜ, f i) + (Sᶜ).card * t ^ 2) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · have h : ∀ i ∈ S, (if i ∈ S then f i - t else f i + t) ^ 2 = (f i - t) ^ 2 :=
        fun i hi ↦ by simp [hi]
      rw [Finset.sum_congr rfl h]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · have h : ∀ i ∈ Sᶜ, (if i ∈ S then f i - t else f i + t) ^ 2 = (f i + t) ^ 2 :=
        fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      rw [Finset.sum_congr rfl h]
      simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
  have h3 : ∑ i, f i = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i := (Finset.sum_add_sum_compl S f).symm
  have h4 : ∑ i, f i ^ 2 = (∑ i ∈ S, f i ^ 2) + ∑ i ∈ Sᶜ, f i ^ 2 :=
    (Finset.sum_add_sum_compl S _).symm
  rw [h1, h2, h3, h4, hS]
  field_simp
  ring

/- The linear coefficient of `varOf_shift` in terms of the means of the two groups. -/
private lemma shift_coeff_eq [DecidableEq L] (f : L → ℝ) (S : Finset L) (hS : S.Nonempty)
    (hSc : (Sᶜ).Nonempty) :
    2 * ((∑ i ∈ Sᶜ, f i) - ∑ i ∈ S, f i) / Fintype.card L -
        2 * (∑ i, f i) * (Fintype.card L - 2 * S.card) / (Fintype.card L) ^ 2 =
      4 * S.card * (Fintype.card L - S.card) / (Fintype.card L) ^ 2 *
        ((𝔼 i ∈ Sᶜ, f i) - 𝔼 i ∈ S, f i) := by
  have hn : (0 : ℝ) < Fintype.card L := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨hS.choose⟩
  have ha : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hb : (0 : ℝ) < (Sᶜ).card := by exact_mod_cast hSc.card_pos
  have hc : ((Sᶜ).card : ℝ) = Fintype.card L - S.card := by
    rw [Finset.card_compl]
    have := S.card_le_univ
    push_cast [this]
    ring
  have h3 : ∑ i, f i = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i := (Finset.sum_add_sum_compl S f).symm
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, h3, hc]
  rw [hc] at hb
  field_simp
  ring

end Algebra

/-! ### Derivatives of a quadratic on a right neighbourhood -/

/- If a function agrees with a quadratic polynomial on $[0, \varepsilon]$, its right derivative
at $0$ is the linear coefficient and its second right derivative is twice the quadratic one. -/
private lemma derivWithin_of_eq_quadratic {φ : ℝ → ℝ} {ε c₀ c₁ c₂ : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc 0 ε, φ t = c₀ + c₁ * t + c₂ * t ^ 2) :
    derivWithin φ (Set.Ici 0) 0 = c₁ ∧
      derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 = 2 * c₂ := by
  have hd : ∀ t ∈ Set.Ico 0 ε, derivWithin φ (Set.Ici 0) t = c₁ + 2 * c₂ * t := by
    intro t ht
    have hQ : HasDerivAt (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) (c₁ + 2 * c₂ * t) t := by
      have := HasDerivAt.add (HasDerivAt.const_add c₀ (HasDerivAt.const_mul c₁ (hasDerivAt_id t)))
        (HasDerivAt.const_mul c₂ (HasDerivAt.pow (hasDerivAt_id t) 2))
      convert this using 1
      · funext u
        simp only [Pi.add_apply, id, Pi.pow_apply]
      · simp only [id]
        push_cast
        ring
    have hev : φ =ᶠ[nhdsWithin t (Set.Ici 0)] fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 := by
      filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds ht.2)] with u hu
      exact h u ⟨hu.1, hu.2.le⟩
    exact (hQ.hasDerivWithinAt.congr_of_eventuallyEq hev (h t ⟨ht.1, ht.2.le⟩)).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)
  refine ⟨by simpa using hd 0 ⟨le_rfl, hε⟩, ?_⟩
  have hL : HasDerivAt (fun t ↦ c₁ + 2 * c₂ * t) (2 * c₂) 0 := by
    simpa using HasDerivAt.const_add c₁ (HasDerivAt.const_mul (2 * c₂) (hasDerivAt_id (0 : ℝ)))
  have hev : derivWithin φ (Set.Ici 0) =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun t ↦ c₁ + 2 * c₂ * t := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hε)] with u hu
    exact hd u ⟨hu.1, hu.2⟩
  exact (hL.hasDerivWithinAt.congr_of_eventuallyEq hev
    (by simpa using hd 0 ⟨le_rfl, hε⟩)).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

namespace MetricTree

variable {L : Type} [Fintype L] (T : MetricTree L)

/-- The point at distance $s$ from $c$ on the edge from $c$ to $d$ of a tree with edge lengths is
the point $p$: both are at the same distance from every vertex.

Source: derived here. -/
def RepresentsAt (c d : T.V) (s : ℝ) (p : Point T) : Prop :=
  ∀ z, T.toPoint z c d s = T.dist z p

omit [Fintype L] in
/-- **Unfolding the representation of a point.** The point at distance $s$ from $c$ on the edge from
$c$ to $d$ represents a point $p$ of a tree with edge lengths exactly when it is at the same
distance as $p$ from every vertex.

Source: derived here. -/
lemma representsAt_iff {c d : T.V} {s : ℝ} {p : Point T} :
    T.RepresentsAt c d s p ↔ ∀ z, T.toPoint z c d s = T.dist z p :=
  Iff.rfl

/-- **Direction at a point.** A direction at a point $p$ of a tree with edge lengths is an edge from
$c$ to $d$ of length $w$ and a position $y$ with $0 \le y < w$ at which the point of the edge is
$p$; moving from $p$ along it goes towards $d$.

Source: derived here. -/
def IsDirection (p : Point T) (c d : T.V) (y : ℝ) : Prop :=
  T.G.Adj c d ∧ 0 ≤ y ∧ y < T.len s(c, d) ∧ T.RepresentsAt c d y p

omit [Fintype L] in
/-- **Unfolding directions.** An edge from $c$ to $d$ of length $w$ with a position $y$ is a
direction at a point $p$ of a tree with edge lengths exactly when $c$ and $d$ are adjacent,
$0 \le y < w$, and the point at distance $y$ from $c$ on the edge represents $p$.

Source: derived here. -/
lemma isDirection_iff {p : Point T} {c d : T.V} {y : ℝ} :
    T.IsDirection p c d y ↔
      T.G.Adj c d ∧ 0 ≤ y ∧ y < T.len s(c, d) ∧ T.RepresentsAt c d y p :=
  Iff.rfl

/-- **The variance along a direction.** For an edge from $c$ to $d$ of a tree with edge lengths and
a position $y$ on it, the function $t \mapsto \operatorname{var}$ at the point at distance $y + t$
from $c$, where $\operatorname{var}$ is the variance of the distances from the leaves.

Source: derived here. -/
noncomputable def varAlong (c d : T.V) (y t : ℝ) : ℝ :=
  𝔼 i, (T.toPoint (T.leaf i).1 c d (y + t) - 𝔼 j, T.toPoint (T.leaf j).1 c d (y + t)) ^ 2

/-- **Unfolding the variance along a direction.** For an edge from $c$ to $d$ of a tree with edge
lengths and positions $y$ and $t$, the variance along the direction is the variance of the distances
from the leaves to the point at distance $y + t$ from $c$ on the edge.

Source: derived here. -/
lemma varAlong_def (c d : T.V) (y t : ℝ) :
    T.varAlong c d y t =
      𝔼 i, (T.toPoint (T.leaf i).1 c d (y + t) - 𝔼 j, T.toPoint (T.leaf j).1 c d (y + t)) ^ 2 :=
  (rfl)

/-- **Local minimum-variance point.** A point $p_0$ of a tree with edge lengths is a local MV when,
along every direction at $p_0$, the function $t \mapsto \operatorname{var}(p_t)$, where $p_t$ is
the point reached after moving a distance $t$ from $p_0$ and $\operatorname{var}$ is the variance
of the distances from the leaves, has right derivative $0$ at $t = 0$ and a non-negative second
right derivative there.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and definitions,
Eq 1)][mai2017minimum]. -/
def IsLocalMV (p : Point T) : Prop :=
  ∀ c d y, T.IsDirection p c d y →
    derivWithin (T.varAlong c d y) (Set.Ici 0) 0 = 0 ∧
      0 ≤ derivWithin (derivWithin (T.varAlong c d y) (Set.Ici 0)) (Set.Ici 0) 0

/-- **Unfolding local minimum-variance points.** A point $p$ of a tree with edge lengths is a local
MV exactly when, along every direction at $p$, the variance has right derivative $0$ at $0$ and a
non-negative second right derivative at $0$.

Source: derived here. -/
lemma isLocalMV_iff {p : Point T} :
    T.IsLocalMV p ↔ ∀ c d y, T.IsDirection p c d y →
      derivWithin (T.varAlong c d y) (Set.Ici 0) 0 = 0 ∧
        0 ≤ derivWithin (derivWithin (T.varAlong c d y) (Set.Ici 0)) (Set.Ici 0) 0 :=
  Iff.rfl

/-- The edge from $c$ to $d$ of a tree with edge lengths contains the point $p$, its ends included:
$p$ is the point at some distance $y$ from $c$ with $0 \le y \le$ the length of the edge.

Source: derived here. -/
def ContainsPoint (c d : T.V) (p : Point T) : Prop :=
  T.G.Adj c d ∧ ∃ y ∈ Set.Icc 0 (T.len s(c, d)), T.RepresentsAt c d y p

omit [Fintype L] in
/-- **Unfolding the edges containing a point.** An edge from $c$ to $d$ of length $w$ of a tree with
edge lengths contains a point $p$ exactly when $c$ and $d$ are adjacent and some point at distance
$y \in [0, w]$ from $c$ on the edge represents $p$.

Source: derived here. -/
lemma containsPoint_iff {c d : T.V} {p : Point T} :
    T.ContainsPoint c d p ↔ T.G.Adj c d ∧ ∃ y ∈ Set.Icc 0 (T.len s(c, d)), T.RepresentsAt c d y p :=
  Iff.rfl

/-- **Balance point.** A point $p$ of a tree with edge lengths is a balance point when, for every
edge $\{c, d\}$ containing $p$ (its ends included), the leaves on the side of $d$ and the leaves
on the side of $c$ have the same mean distance to $p$:

$$\frac{1}{|S_d|}\sum_{i \in S_d} d_i(p) = \frac{1}{|S_c|}\sum_{i \in S_c} d_i(p),$$

where $S_d$ and $S_c$ are the two sets of leaves and $d_i(p)$ is the path length from leaf $i$ to
$p$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and definitions,
Eq 2)][mai2017minimum]. -/
def IsBalanced (p : Point T) : Prop :=
  ∀ c d, T.ContainsPoint c d p →
    𝔼 i ∈ leafSide T c d, T.leafDist p i = 𝔼 i ∈ leafSide T d c, T.leafDist p i

/-- **Unfolding balance points.** A point $p$ of a tree with edge lengths is a balance point exactly
when, for every edge $\{c, d\}$ containing it, the leaves on the side of $d$ and the leaves on the
side of $c$ have the same mean distance to $p$.

Source: derived here. -/
lemma isBalanced_iff {p : Point T} :
    T.IsBalanced p ↔ ∀ c d, T.ContainsPoint c d p →
      𝔼 i ∈ leafSide T c d, T.leafDist p i = 𝔼 i ∈ leafSide T d c, T.leafDist p i :=
  Iff.rfl

private lemma var_eq_varOf (p : Point T) : T.var p = varOf (T.leafDist p) := rfl

private lemma varAlong_eq_varOf (c d : T.V) (y t : ℝ) :
    T.varAlong c d y t = varOf fun i ↦ T.toPoint (T.leaf i).1 c d (y + t) := rfl

private lemma compl_side [DecidableEq L] {c d : T.V} (hcd : T.G.Adj c d) :
    (leafSide T c d)ᶜ = leafSide T d c := by
  rw [Cslib.Bioinformatics.Phylogenetics.NeighborJoining.side_swap T.isTree hcd.symm,
    Finset.compl_eq_univ_sdiff]

/-- The factor $4 k (n - k) / n^2$ of an edge $\{c, d\}$ of a tree with edge lengths and $n$ leaves,
where $k$ is the number of leaves on the side of $d$.

Source: derived here. -/
private noncomputable def edgeFactor (c d : T.V) : ℝ :=
  4 * (leafSide T c d).card * (Fintype.card L - (leafSide T c d).card) / (Fintype.card L) ^ 2

private lemma edgeFactor_pos {c d : T.V} (hcd : T.G.Adj c d) : 0 < T.edgeFactor c d := by
  classical
  have ha : (0 : ℝ) < (leafSide T c d).card := by exact_mod_cast (T.side_nonempty hcd).card_pos
  have hb : (0 : ℝ) < (leafSide T d c).card := by exact_mod_cast (T.side_nonempty hcd.symm).card_pos
  have hc : ((leafSide T d c).card : ℝ) = Fintype.card L - (leafSide T c d).card := by
    rw [← T.compl_side hcd, Finset.card_compl]
    have := (leafSide T c d).card_le_univ
    push_cast [this]
    ring
  unfold edgeFactor
  rw [hc] at hb
  have hn : (0 : ℝ) < Fintype.card L := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(T.side_nonempty hcd).choose⟩
  exact div_pos (mul_pos (mul_pos (by norm_num) ha) hb) (by positivity)

/- **The variance along a direction.** Moving a distance `t` from a point `p` along a direction
changes the variance by a quadratic polynomial whose linear coefficient is a positive multiple
of the difference of the mean distances of the two sides. -/
private lemma varAlong_eq {p : Point T} {c d : T.V} {y : ℝ} (h : T.IsDirection p c d y) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (T.len s(c, d) - y)) :
    T.varAlong c d y t = T.var p +
      T.edgeFactor c d * ((𝔼 i ∈ leafSide T d c, T.leafDist p i) -
        (𝔼 i ∈ leafSide T c d, T.leafDist p i)) * t + T.edgeFactor c d * t ^ 2 := by
  classical
  obtain ⟨hcd, hy0, hyl, hrep⟩ := h
  have hfun : (fun i ↦ T.toPoint (T.leaf i).1 c d (y + t)) =
      fun i ↦ if i ∈ leafSide T c d then T.leafDist p i - t else T.leafDist p i + t := by
    funext i
    rw [leafDist, ← hrep]
    split_ifs with hi
    · rw [T.mem_side hcd] at hi
      rw [T.toPoint_eq_sub hcd hi (by linarith [ht.1]), T.toPoint_eq_sub hcd hi hy0]
      ring
    · rw [T.mem_side hcd, not_lt] at hi
      have hlt : T.G.dist (T.leaf i).1 c < T.G.dist (T.leaf i).1 d := by
        rcases T.dist_cases hcd (T.leaf i).1 with h' | h'
        · rw [SimpleGraph.dist_comm (u := (T.leaf i).1) (v := c),
            SimpleGraph.dist_comm (u := (T.leaf i).1) (v := d)] at hi
          omega
        · rw [SimpleGraph.dist_comm (u := (T.leaf i).1) (v := c),
            SimpleGraph.dist_comm (u := (T.leaf i).1) (v := d)]
          omega
      rw [T.toPoint_eq_add hcd hlt (by linarith [ht.2]), T.toPoint_eq_add hcd hlt hyl.le]
      ring
  have hne : (Fintype.card L : ℝ) ≠ 0 := by
    have : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨(T.side_nonempty hcd).choose⟩
    positivity
  rw [varAlong_eq_varOf, var_eq_varOf, hfun, varOf_shift _ _ _ hne,
    shift_coeff_eq _ _ (T.side_nonempty hcd)
      (by rw [T.compl_side hcd]; exact T.side_nonempty hcd.symm),
    T.compl_side hcd]
  unfold edgeFactor
  congr 1
  field_simp
  ring

private lemma deriv_varAlong {p : Point T} {c d : T.V} {y : ℝ} (h : T.IsDirection p c d y) :
    derivWithin (T.varAlong c d y) (Set.Ici 0) 0 = T.edgeFactor c d *
        ((𝔼 i ∈ leafSide T d c, T.leafDist p i) - (𝔼 i ∈ leafSide T c d, T.leafDist p i)) ∧
      derivWithin (derivWithin (T.varAlong c d y) (Set.Ici 0)) (Set.Ici 0) 0 =
        2 * T.edgeFactor c d :=
  derivWithin_of_eq_quadratic (sub_pos.mpr h.2.2.1) fun _ ht ↦ T.varAlong_eq h ht

/-- **Local minimum-variance points are the balance points.** In a tree with positive edge lengths,
a point $p$ is a local MV (along every direction at $p$, the variance of the distances from the
leaves has right derivative $0$ and a non-negative second right derivative) if and only if it is a
balance point (for every edge containing $p$, the leaves on its two sides have the same mean
distance to $p$).

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Motivation for MV rooting,
Proposition 1)][mai2017minimum]. -/
theorem isLocalMV_iff_isBalanced (p : Point T) : T.IsLocalMV p ↔ T.IsBalanced p := by
  constructor
  · intro hmv c d ⟨hcd, y, hy, hrep⟩
    rcases hy.2.lt_or_eq with hlt | heq
    · have hdir : T.IsDirection p c d y := ⟨hcd, hy.1, hlt, hrep⟩
      have h0 := (hmv c d y hdir).1
      rw [(T.deriv_varAlong hdir).1] at h0
      have := T.edgeFactor_pos hcd
      have := (mul_eq_zero.mp h0).resolve_left this.ne'
      linarith
    · have hdir : T.IsDirection p d c 0 := by
        refine ⟨hcd.symm, le_rfl, by rw [Sym2.eq_swap]; exact T.len_pos_of_adj hcd, fun z ↦ ?_⟩
        rw [T.toPoint_zero hcd.symm, ← hrep z, heq, T.toPoint_len hcd]
      have h0 := (hmv d c 0 hdir).1
      rw [(T.deriv_varAlong hdir).1] at h0
      have := T.edgeFactor_pos hcd.symm
      have := (mul_eq_zero.mp h0).resolve_left this.ne'
      linarith
  · intro hbal c d y hdir
    rw [(T.deriv_varAlong hdir).1, (T.deriv_varAlong hdir).2,
      hbal c d ⟨hdir.1, y, ⟨hdir.2.1, hdir.2.2.1.le⟩, hdir.2.2.2⟩]
    exact ⟨by ring, by linarith [T.edgeFactor_pos hdir.1]⟩

/-! ### Global minimum-variance points -/

/-- **Global minimum-variance point.** A point $p_0$ of a tree with edge lengths is a global MV when
$\operatorname{var}(p_0) \le \operatorname{var}(p)$ for every point $p$, where $\operatorname{var}$
is the variance of the distances from the leaves.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
def IsGlobalMV (p : Point T) : Prop := ∀ q : Point T, T.var p ≤ T.var q

/-- **Unfolding global minimum-variance points.** A point $p$ of a tree with edge lengths is a
global MV exactly when $\operatorname{var}(p) \le \operatorname{var}(q)$ for every point $q$.

Source: derived here. -/
lemma isGlobalMV_iff {p : Point T} : T.IsGlobalMV p ↔ ∀ q : Point T, T.var p ≤ T.var q :=
  Iff.rfl

omit [Fintype L] in
private lemma vdist_pos {z v : T.V} (h : z ≠ v) : 0 < vdist T z v := by
  obtain ⟨P, hP, -⟩ := T.isTree.existsUnique_path z v
  rw [T.vdist_eq P hP]
  cases P with
  | nil => exact absurd rfl h
  | cons hadj Q =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have := T.len_pos_of_adj hadj
    have := T.walkLength_nonneg Q
    linarith

/- The sides of the neighbours of a vertex `w` cover the leaves other than `w` once each. -/
private lemma sum_sides (w : T.V) (g : L → ℝ) :
    ∑ e ∈ T.G.neighborFinset w, ∑ i ∈ leafSide T w e, g i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ (T.leaf i).1 ≠ w), g i := by
  classical
  rw [Finset.sum_comm' (t' := Finset.univ.filter (fun i ↦ (T.leaf i).1 ≠ w))
    (s' := fun i ↦ (T.G.neighborFinset w).filter fun e ↦ i ∈ leafSide T w e)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    obtain ⟨e, ⟨he, hie⟩, huniq⟩ := T.existsUnique_mem_side hi.2
    rw [Finset.sum_const, Finset.card_eq_one.mpr ⟨e, ?_⟩, one_smul]
    ext e'
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ huniq e' h, fun h ↦ h ▸ ⟨he, hie⟩⟩
  · intro e i
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hi⟩
      refine ⟨⟨he, hi⟩, fun hw ↦ ?_⟩
      rw [T.mem_side he, hw, SimpleGraph.dist_self] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · rintro ⟨⟨he, hi⟩, -⟩
      exact ⟨he, hi⟩

/- A function `s ↦ var` along an edge is continuous. -/
private lemma continuous_varAlong (c d : T.V) :
    Continuous fun s ↦ varOf fun i ↦ T.toPoint (T.leaf i).1 c d s := by
  unfold varOf toPoint
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

/-- **A global minimum-variance point exists.** Every tree with positive edge lengths and at least
one leaf has a point $p_0$ with $\operatorname{var}(p_0) \le \operatorname{var}(p)$ for every point
$p$, where $\operatorname{var}$ is the variance of the distances from the leaves.

Source: derived here. -/
lemma exists_isGlobalMV [Nonempty L] : ∃ p : Point T, T.IsGlobalMV p := by
  classical
  let F : T.V → T.V → ℝ → ℝ := fun c d s ↦ varOf fun i ↦ T.toPoint (T.leaf i).1 c d s
  have hmin : ∀ c d : T.V, T.G.Adj c d → ∃ s ∈ Set.Icc 0 (T.len s(c, d)),
      ∀ s' ∈ Set.Icc 0 (T.len s(c, d)), F c d s ≤ F c d s' := by
    intro c d hcd
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (T.len_pos_of_adj hcd).le) (T.continuous_varAlong c d).continuousOn
    exact ⟨s, hs, fun s' hs' ↦ hmin hs'⟩
  choose! sel hsel hselmin using hmin
  let E : Finset (T.V × T.V) := Finset.univ.filter fun e ↦ T.G.Adj e.1 e.2
  have hE : E.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty L›
    have hdeg := (T.leaf i).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨e, he⟩ := hdeg
    have : e ∈ T.G.neighborFinset (T.leaf i).1 := by rw [he]; exact Finset.mem_singleton_self e
    exact ⟨((T.leaf i).1, e), by simpa [E] using this⟩
  obtain ⟨e, heE, hemin⟩ := E.exists_min_image (fun e ↦ F e.1 e.2 (sel e.1 e.2)) hE
  have he : T.G.Adj e.1 e.2 := by simpa [E] using heE
  refine ⟨⟨e.1, e.2, he, sel e.1 e.2, (hsel _ _ he).1, (hsel _ _ he).2⟩, fun q ↦ ?_⟩
  have h1 := hemin (q.a, q.b) (by simpa [E] using q.adj)
  have h2 := hselmin q.a q.b q.adj q.pos ⟨q.pos_nonneg, q.pos_le⟩
  exact h1.trans h2

/- At a global minimum-variance point, the variance does not decrease in any direction. -/
private lemma deriv_nonneg_of_isGlobalMV {p : Point T} (hp : T.IsGlobalMV p) {c d : T.V} {y : ℝ}
    (h : T.IsDirection p c d y) :
    0 ≤ (𝔼 i ∈ leafSide T d c, T.leafDist p i) - (𝔼 i ∈ leafSide T c d, T.leafDist p i) := by
  by_contra hneg
  obtain ⟨D, hD⟩ : ∃ D, D = (𝔼 i ∈ leafSide T d c, T.leafDist p i) -
      (𝔼 i ∈ leafSide T c d, T.leafDist p i) := ⟨_, rfl⟩
  rw [← hD] at hneg
  replace hneg := not_le.mp hneg
  have hK := T.edgeFactor_pos h.1
  have hl : 0 < T.len s(c, d) - y := sub_pos.mpr h.2.2.1
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t, 0 < t ∧ t ≤ T.len s(c, d) - y ∧ t ≤ -D / 2 :=
    ⟨min (T.len s(c, d) - y) (-D / 2), lt_min hl (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have hq : T.var p ≤ T.varAlong c d y t := hp ⟨c, d, h.1, y + t, by linarith [h.2.1], by linarith⟩
  rw [T.varAlong_eq h ⟨ht0.le, ht1⟩, ← hD] at hq
  have : T.edgeFactor c d * t * (D + t) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hK ht0) (by linarith)
  nlinarith

/- The two group means compared with the overall mean. -/
private lemma mean_split [DecidableEq L] (f : L → ℝ) (S : Finset L) (hS : S.Nonempty)
    (hSc : (Sᶜ).Nonempty) :
    ((𝔼 i ∈ S, f i) ≤ 𝔼 i ∈ Sᶜ, f i ↔ ∑ i ∈ S, f i ≤ S.card * 𝔼 i, f i) ∧
      ((𝔼 i ∈ S, f i) = 𝔼 i ∈ Sᶜ, f i ↔ ∑ i ∈ S, f i = S.card * 𝔼 i, f i) := by
  have ha : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hb : (0 : ℝ) < (Sᶜ).card := by exact_mod_cast hSc.card_pos
  have hn : (Fintype.card L : ℝ) = S.card + (Sᶜ).card := by
    rw [Finset.card_compl]
    have := S.card_le_univ
    push_cast [this]
    ring
  have h3 : ∑ i, f i = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i := (Finset.sum_add_sum_compl S f).symm
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  rw [h3, hn]
  set A := ∑ i ∈ S, f i
  set B := ∑ i ∈ Sᶜ, f i
  set a : ℝ := (S.card : ℝ)
  set b : ℝ := ((Sᶜ).card : ℝ)
  constructor
  · rw [div_le_div_iff₀ ha hb, mul_div_assoc', le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_div_iff ha.ne' hb.ne', mul_div_assoc', eq_div_iff (by positivity)]
    constructor <;> intro h <;> nlinarith

/- **At a vertex, a global minimum-variance point is balanced.** -/
private lemma balanced_at_vertex {p : Point T} (hp : T.IsGlobalMV p) {w : T.V}
    (hw : ∀ z, T.dist z p = vdist T z w) {e : T.V} (hwe : T.G.Adj w e) :
    (𝔼 i ∈ leafSide T w e, T.leafDist p i) = (𝔼 i ∈ leafSide T e w, T.leafDist p i) := by
  classical
  set f := T.leafDist p
  -- in every direction from `w`, the variance does not decrease
  have hdir : ∀ e', T.G.Adj w e' →
      ∑ i ∈ leafSide T w e', f i ≤ (leafSide T w e').card * 𝔼 i, f i := by
    intro e' he'
    have h := T.deriv_nonneg_of_isGlobalMV hp (c := w) (d := e') (y := 0)
      ⟨he', le_rfl, T.len_pos_of_adj he', fun z ↦ by rw [T.toPoint_zero he', hw z]⟩
    rw [← T.compl_side he'] at h
    exact (mean_split f _ (T.side_nonempty he')
      (by rw [T.compl_side he']; exact T.side_nonempty he'.symm)).1.mp (by linarith)
  have hsum := Finset.sum_le_sum fun e' (he' : e' ∈ T.G.neighborFinset w) ↦
    hdir e' ((SimpleGraph.mem_neighborFinset _ _ _).mp he')
  have hcount := T.sum_sides w (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hcount
  rw [T.sum_sides w f, ← Finset.sum_mul, hcount] at hsum
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by
    change 0 ≤ T.dist _ p
    rw [hw]
    exact T.vdist_nonneg _ _
  by_cases hleaf : ∃ i₀, (T.leaf i₀).1 = w
  · -- `w` is a leaf: the variance decreases into the tree, a contradiction
    exfalso
    obtain ⟨i₀, hi₀⟩ := hleaf
    have hfilter : Finset.univ.filter (fun i ↦ (T.leaf i).1 ≠ w) = Finset.univ.erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro h rfl
        exact h hi₀
      · intro h h'
        exact h (T.leaf.injective (Subtype.ext (h'.trans hi₀.symm)))
    have hfi₀ : f i₀ = 0 := by
      change T.dist _ p = 0
      rw [hw, hi₀, cost_self]
    obtain ⟨j, hj⟩ := T.side_nonempty hwe
    have hji : j ≠ i₀ := by
      rintro rfl
      rw [T.mem_side hwe, hi₀, SimpleGraph.dist_self] at hj
      exact Nat.not_lt_zero _ hj
    have hfj : 0 < f j := by
      change 0 < T.dist _ p
      rw [hw]
      exact T.vdist_pos fun h ↦ hji (T.leaf.injective (Subtype.ext (h.trans hi₀.symm)))
    rw [hfilter, Finset.sum_erase_eq_sub (Finset.mem_univ _), hfi₀, sub_zero,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hsum
    have hmean : (𝔼 i, f i) * Fintype.card L = ∑ i, f i := by
      rw [Fintype.expect_eq_sum_div_card]
      have : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
      field_simp
    have hpos : 0 < ∑ i, f i :=
      lt_of_lt_of_le hfj (Finset.single_le_sum (fun i _ ↦ hf0 i) (Finset.mem_univ j))
    have h1 : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr ⟨j⟩
    push_cast [h1] at hsum
    nlinarith
  · replace hleaf : ∀ i, (T.leaf i).1 ≠ w := fun i h ↦ hleaf ⟨i, h⟩
    have hfilter : Finset.univ.filter (fun i ↦ (T.leaf i).1 ≠ w) = Finset.univ := by
      ext i
      simp [hleaf i]
    rw [hfilter] at hsum hcount
    -- equality throughout
    have hmean : ((Finset.univ : Finset L).card : ℝ) * (𝔼 i, f i) = ∑ i, f i := by
      rw [Fintype.expect_eq_sum_div_card]
      obtain ⟨j, -⟩ := T.side_nonempty hwe
      have : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
      rw [Finset.card_univ]
      field_simp
    have hsum' : ∑ e' ∈ T.G.neighborFinset w,
        ((leafSide T w e').card * (𝔼 i, f i) - ∑ i ∈ leafSide T w e', f i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcount, T.sum_sides w f, hfilter, hmean]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' ↦ sub_nonneg.mpr
      (hdir e' ((SimpleGraph.mem_neighborFinset _ _ _).mp he'))).mp hsum' e
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr hwe)
    have := (mean_split f _ (T.side_nonempty hwe)
      (by rw [T.compl_side hwe]; exact T.side_nonempty hwe.symm)).2.mpr (by linarith)
    rwa [T.compl_side hwe] at this

/-- **A global minimum-variance point is a balance point.** In a tree with positive edge lengths, a
point minimizing the variance of the distances from the leaves is a balance point: for every edge
containing it, the leaves on its two sides have the same mean distance to it.

Source: derived here; it combines Propositions 1 and 3 of [U. Mai, E. Sayyari and S. Mirarab,
*Minimum variance rooting of phylogenetic trees and implications for species tree reconstruction*
(Materials and methods, Motivation for MV rooting)][mai2017minimum]. -/
lemma isBalanced_of_isGlobalMV {p : Point T} (hp : T.IsGlobalMV p) : T.IsBalanced p := by
  intro c d ⟨hcd, y, hy, hrep⟩
  rcases hy.1.lt_or_eq with hy0 | hy0
  · rcases hy.2.lt_or_eq with hyl | hyl
    · have h1 := T.deriv_nonneg_of_isGlobalMV hp ⟨hcd, hy.1, hyl, hrep⟩
      have h2 := T.deriv_nonneg_of_isGlobalMV hp (c := d) (d := c) (y := T.len s(d, c) - y)
        ⟨hcd.symm, by rw [Sym2.eq_swap]; linarith, by rw [Sym2.eq_swap]; linarith,
          fun z ↦ by rw [Sym2.eq_swap, T.toPoint_swap, hrep]⟩
      linarith
    · exact (T.balanced_at_vertex hp (w := d) (fun z ↦ by
        rw [← hrep z, hyl, T.toPoint_len hcd]) hcd.symm).symm
  · exact T.balanced_at_vertex hp (w := c) (fun z ↦ by
      rw [← hrep z, ← hy0, T.toPoint_zero hcd]) hcd

/-- **Local minimum-variance points exist, and the global ones are local.** Every tree with positive
edge lengths and at least one leaf has a local MV, and every global MV (a point minimizing the
variance of the distances from the leaves) is a local MV.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Motivation for MV rooting,
Propositions 2 and 3)][mai2017minimum]. -/
theorem exists_isLocalMV_and_isLocalMV_of_isGlobalMV [Nonempty L] :
    (∃ p, T.IsLocalMV p) ∧ ∀ p, T.IsGlobalMV p → T.IsLocalMV p := by
  have h : ∀ p, T.IsGlobalMV p → T.IsLocalMV p := fun p hp ↦
    (T.isLocalMV_iff_isBalanced p).mpr (T.isBalanced_of_isGlobalMV hp)
  obtain ⟨p, hp⟩ := T.exists_isGlobalMV
  exact ⟨⟨p, h p hp⟩, h⟩

/-! ### More distances in a tree -/

omit [Fintype L] in
/- The path length to a vertex is at most the path length to another vertex plus the length of
any walk between them. -/
private lemma vdist_le_add_walkLength (z : T.V) {u v : T.V} (W : T.G.Walk u v) :
    vdist T z v ≤ vdist T z u + (W.edges.map T.len).sum := by
  induction W with
  | nil => simp
  | @cons u u' v hadj W ih =>
    have h1 := T.vdist_le_add_of_adj hadj.symm z
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [Sym2.eq_swap] at h1
    linarith

omit [Fintype L] in
lemma vdist_triangle (z u v : T.V) : vdist T z v ≤ vdist T z u + vdist T u v := by
  obtain ⟨P, hP, -⟩ := T.isTree.existsUnique_path u v
  rw [T.vdist_eq P hP]
  exact T.vdist_le_add_walkLength z P

omit [Fintype L] in
/- **Paths across an edge.** If `i` is on the side of `b` and `z` on the side of `a` of an edge
`{a, b}`, the path from `i` to `z` runs through `a`. -/
private lemma vdist_eq_add_of_sides {a b i z : T.V} (hab : T.G.Adj a b)
    (hi : T.G.dist i b < T.G.dist i a) (hz : T.G.dist z a < T.G.dist z b) :
    vdist T i z = vdist T i a + vdist T a z := by
  open Cslib.Bioinformatics.Phylogenetics.TreeBridge in
  obtain ⟨P, hP, -⟩ := T.isTree.existsUnique_path i z
  have he : s(a, b) ∈ P.edges := by
    by_contra he
    have hiz := (P.toDeleteEdge _ he).reachable
    have hza := (reachable_deleteEdges_iff_dist_lt T.isTree hab z).mpr hz
    have hib := (reachable_deleteEdges_iff_dist_lt T.isTree hab.symm i).mpr hi
    rw [Sym2.eq_swap] at hib
    have hba := hib.symm.trans (hiz.trans hza)
    have := (reachable_deleteEdges_iff_dist_lt T.isTree hab b).mp hba
    simp at this
  have ha := P.fst_mem_support_of_mem_edges he
  have hspec := P.take_spec ha
  have hedges : P.edges = (P.takeUntil a ha).edges ++ (P.dropUntil a ha).edges := by
    rw [← SimpleGraph.Walk.edges_append, hspec]
  rw [T.vdist_eq P hP, T.vdist_eq _ (hP.takeUntil ha), T.vdist_eq _ (hP.dropUntil ha)]
  simp [hedges]

omit [Fintype L] in
/- The two ends of an edge other than `{a, b}` are on the same side of `{a, b}`. -/
private lemma dist_lt_iff_of_adj {a b a₀ b₀ : T.V} (hab : T.G.Adj a b) (h₀ : T.G.Adj a₀ b₀)
    (hne : s(a₀, b₀) ≠ s(a, b)) :
    T.G.dist a₀ a < T.G.dist a₀ b ↔ T.G.dist b₀ a < T.G.dist b₀ b := by
  open Cslib.Bioinformatics.Phylogenetics.TreeBridge in
  have hH : (T.G.deleteEdges {s(a, b)}).Adj a₀ b₀ := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨h₀, hne⟩
  rw [← reachable_deleteEdges_iff_dist_lt T.isTree hab a₀,
    ← reachable_deleteEdges_iff_dist_lt T.isTree hab b₀]
  exact ⟨fun h ↦ hH.symm.reachable.trans h, fun h ↦ hH.reachable.trans h⟩

/-! ### The same point -/

/-- The same point of a tree with edge lengths, described from the other end $b$ of its edge
$\{a, b\}$: at distance $w - x$ from $b$ instead of $x$ from $a$, $w$ being the length of the edge.

Source: derived here. -/
private def Point.flip (p : Point T) : Point T :=
  ⟨p.b, p.a, p.adj.symm, T.len s(p.a, p.b) - p.pos, by linarith [p.pos_le],
    by rw [Sym2.eq_swap]; linarith [p.pos_nonneg]⟩

omit [Fintype L] in
private lemma same_flip (p : Point T) : T.Same (Point.flip T p) p := fun z ↦ by
  simp only [dist, Point.flip]
  exact T.toPoint_swap z p.a p.b p.pos

lemma isBalanced_congr {p q : Point T} (h : T.Same p q) : T.IsBalanced p ↔ T.IsBalanced q := by
  have hl : T.leafDist p = T.leafDist q := funext fun i ↦ h _
  have h' : ∀ z, T.dist z p = T.dist z q := h
  have hc : ∀ c d, T.ContainsPoint c d p ↔ T.ContainsPoint c d q := fun c d ↦ by
    simp only [ContainsPoint, RepresentsAt, h']
  simp only [IsBalanced, hl, hc]

lemma var_congr {p q : Point T} (h : T.Same p q) : T.var p = T.var q := by
  have hl : T.leafDist p = T.leafDist q := funext fun i ↦ h _
  simp only [var, mean, hl]

/-! ### Ultrametric trees -/

/- **Off the true root, a balanced point sits at an end of its edge.** If all leaves are at the
same distance from a point `r` whose edge lies on the side of `a` of the edge `{a, b}` of a
balanced point `p`, then `p` is the vertex `a`. -/
private lemma pos_eq_zero_of_isBalanced {p r : Point T} (hp : T.IsBalanced p)
    (hr : ∀ i j, T.leafDist r i = T.leafDist r j)
    (ha₀ : T.G.dist r.a p.a < T.G.dist r.a p.b) (hb₀ : T.G.dist r.b p.a < T.G.dist r.b p.b) :
    p.pos = 0 := by
  obtain ⟨i₀, -⟩ := T.side_nonempty p.adj
  obtain ⟨h, hh⟩ : ∃ h, h = T.leafDist r i₀ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = T.toPoint p.a r.a r.b r.pos := ⟨_, rfl⟩
  -- the leaves beyond `b` reach `r` through `a`
  have hfar : ∀ i ∈ leafSide T p.a p.b, T.leafDist p i = h - ρ - p.pos := by
    intro i hi
    rw [T.mem_side p.adj] at hi
    have e₁ := T.vdist_eq_add_of_sides p.adj hi ha₀
    have e₂ := T.vdist_eq_add_of_sides p.adj hi hb₀
    have hri : T.leafDist r i = vdist T (T.leaf i).1 p.a + ρ := by
      rw [hρ]
      simp only [leafDist, dist, toPoint, e₁, e₂, add_assoc]
      exact min_add_add_left _ _ _
    have hpi : T.leafDist p i = vdist T (T.leaf i).1 p.a - p.pos :=
      T.toPoint_eq_sub p.adj hi p.pos_nonneg
    have := hr i i₀
    rw [hpi]
    linarith
  -- the other leaves are at least as far
  have hnear : ∀ i ∈ leafSide T p.b p.a, h - ρ + p.pos ≤ T.leafDist p i := by
    intro i hi
    rw [T.mem_side p.adj.symm] at hi
    have hpi : T.leafDist p i = vdist T (T.leaf i).1 p.a + p.pos :=
      T.toPoint_eq_add p.adj hi p.pos_le
    have hri : T.leafDist r i ≤ vdist T (T.leaf i).1 p.a + ρ := by
      rw [hρ]
      simp only [leafDist, dist, toPoint]
      rw [← min_add_add_left]
      exact min_le_min (by linarith [T.vdist_triangle (T.leaf i).1 p.a r.a])
        (by linarith [T.vdist_triangle (T.leaf i).1 p.a r.b])
    rw [hpi]
    linarith [hr i i₀]
  have hbal := hp p.a p.b ⟨p.adj, p.pos, ⟨p.pos_nonneg, p.pos_le⟩, fun z ↦ rfl⟩
  rw [(Finset.expect_congr rfl hfar).trans (Finset.expect_const (T.side_nonempty p.adj) _)]
    at hbal
  have := Finset.le_expect (T.side_nonempty p.adj.symm) hnear
  linarith [p.pos_nonneg]

/- On a common edge, the balanced point of an ultrametric tree is its root. -/
private lemma same_of_isBalanced_of_same_edge {p r : Point T} (hp : T.IsBalanced p)
    (hr : ∀ i j, T.leafDist r i = T.leafDist r j) (ha : r.a = p.a) (hb : r.b = p.b) :
    T.Same p r := by
  obtain ⟨i₀, -⟩ := T.side_nonempty p.adj
  obtain ⟨h, hh⟩ : ∃ h, h = T.leafDist r i₀ := ⟨_, rfl⟩
  have hrd : ∀ i, T.leafDist r i = T.toPoint (T.leaf i).1 p.a p.b r.pos := fun i ↦ by
    simp only [leafDist, dist, ha, hb]
  have hfar : ∀ i ∈ leafSide T p.a p.b, T.leafDist p i = h - (p.pos - r.pos) := by
    intro i hi
    rw [T.mem_side p.adj] at hi
    have h1 : T.leafDist p i = vdist T (T.leaf i).1 p.a - p.pos :=
      T.toPoint_eq_sub p.adj hi p.pos_nonneg
    have h2 := hrd i
    rw [T.toPoint_eq_sub p.adj hi r.pos_nonneg] at h2
    have := hr i i₀
    rw [h1]
    linarith
  have hnear : ∀ i ∈ leafSide T p.b p.a, T.leafDist p i = h + (p.pos - r.pos) := by
    intro i hi
    rw [T.mem_side p.adj.symm] at hi
    have h1 : T.leafDist p i = vdist T (T.leaf i).1 p.a + p.pos :=
      T.toPoint_eq_add p.adj hi p.pos_le
    have h2 := hrd i
    have hrl : r.pos ≤ T.len s(p.a, p.b) := by have := r.pos_le; rwa [ha, hb] at this
    rw [T.toPoint_eq_add p.adj hi hrl] at h2
    have := hr i i₀
    rw [h1]
    linarith
  have hbal := hp p.a p.b ⟨p.adj, p.pos, ⟨p.pos_nonneg, p.pos_le⟩, fun z ↦ rfl⟩
  rw [(Finset.expect_congr rfl hfar).trans (Finset.expect_const (T.side_nonempty p.adj) _),
    (Finset.expect_congr rfl hnear).trans
      (Finset.expect_const (T.side_nonempty p.adj.symm) _)] at hbal
  have hpos : p.pos = r.pos := by linarith
  intro z
  simp only [dist, ha, hb, hpos]

/-- **In an ultrametric tree, the true root is the only balance point.** Let $r$ be a point of a
tree with positive edge lengths from which all leaves are at the same distance (the tree is
ultrametric when rooted at $r$). Then a point is a balance point if and only if it is $r$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Motivation for MV rooting, the
paragraph after Proposition 3)][mai2017minimum]. -/
theorem isBalanced_iff_same_of_ultrametric {r : Point T}
    (hr : ∀ i j, T.leafDist r i = T.leafDist r j) (p : Point T) :
    T.IsBalanced p ↔ T.Same p r := by
  constructor
  · intro hp
    -- first reduce to a balanced vertex `w` off the edge of `r`, or to the edge of `r`
    by_cases he : s(p.a, p.b) = s(r.a, r.b)
    · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact T.same_of_isBalanced_of_same_edge hp hr h1.symm h2.symm
      · have hp' := (T.isBalanced_congr (T.same_flip p)).mpr hp
        have := T.same_of_isBalanced_of_same_edge hp' hr h2.symm h1.symm
        exact fun z ↦ (T.same_flip p z).symm.trans (this z)
    · -- `p` is a vertex `w`
      obtain ⟨w, hw⟩ : ∃ w, ∀ z, T.dist z p = vdist T z w := by
        have hside := T.dist_lt_iff_of_adj p.adj r.adj (fun h ↦ he h.symm)
        by_cases ha : T.G.dist r.a p.a < T.G.dist r.a p.b
        · have h0 := T.pos_eq_zero_of_isBalanced hp hr ha (hside.mp ha)
          exact ⟨p.a, fun z ↦ by simp only [dist, h0, T.toPoint_zero p.adj]⟩
        · have ha' : T.G.dist r.a p.b < T.G.dist r.a p.a := by
            rcases T.isTree.dist_eq_dist_add_one_of_adj r.a p.adj with h | h <;> omega
          have hb' : T.G.dist r.b p.b < T.G.dist r.b p.a := by
            have := mt hside.mpr ha
            rcases T.isTree.dist_eq_dist_add_one_of_adj r.b p.adj with h | h <;> omega
          have hp' := (T.isBalanced_congr (T.same_flip p)).mpr hp
          have h0 := T.pos_eq_zero_of_isBalanced hp' hr ha' hb'
          refine ⟨p.b, fun z ↦ ?_⟩
          rw [← T.same_flip p z]
          simp only [dist, Point.flip] at h0 ⊢
          rw [h0, T.toPoint_zero p.adj.symm]
      -- a vertex on the edge of `r`
      by_cases hwr : w = r.a ∨ w = r.b
      · rcases hwr with rfl | rfl
        · have hq : T.Same ⟨r.a, r.b, r.adj, 0, le_rfl, (T.len_pos_of_adj r.adj).le⟩ p :=
            fun z ↦ by rw [hw z]; simp only [dist, T.toPoint_zero r.adj]
          have := T.same_of_isBalanced_of_same_edge ((T.isBalanced_congr hq).mpr hp) hr rfl rfl
          exact fun z ↦ (hq z).symm.trans (this z)
        · have hq : T.Same ⟨r.a, r.b, r.adj, T.len s(r.a, r.b), (T.len_pos_of_adj r.adj).le,
              le_rfl⟩ p := fun z ↦ by rw [hw z]; simp only [dist, T.toPoint_len r.adj]
          have := T.same_of_isBalanced_of_same_edge ((T.isBalanced_congr hq).mpr hp) hr rfl rfl
          exact fun z ↦ (hq z).symm.trans (this z)
      · -- otherwise the edge from `w` towards `r` contradicts balance
        exfalso
        rw [not_or] at hwr
        obtain ⟨c, hwc, hc⟩ := SimpleGraph.exists_parent T.isTree.connected hwr.1
        let q : Point T := ⟨c, w, hwc.symm, T.len s(c, w), (T.len_pos_of_adj hwc.symm).le, le_rfl⟩
        have hq : T.Same q p := fun z ↦ by rw [hw z]; simp only [q, dist, T.toPoint_len hwc.symm]
        have ha : T.G.dist r.a c < T.G.dist r.a w := by omega
        have hne : s(r.a, r.b) ≠ s(c, w) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact hwr.2 h2.symm
          · exact hwr.1 h1.symm
        have hb := (T.dist_lt_iff_of_adj hwc.symm r.adj hne).mp ha
        have h0 := T.pos_eq_zero_of_isBalanced (p := q) ((T.isBalanced_congr hq).mpr hp) hr ha hb
        exact (T.len_pos_of_adj hwc.symm).ne' h0
  · intro hpr
    refine (T.isBalanced_congr hpr).mpr fun c d hcd' ↦ ?_
    obtain ⟨hcd, -⟩ := hcd'
    obtain ⟨i₀, -⟩ := T.side_nonempty hcd
    rw [(Finset.expect_congr rfl (fun i _ ↦ hr i i₀)).trans
        (Finset.expect_const (T.side_nonempty hcd) _),
      (Finset.expect_congr rfl (fun i _ ↦ hr i i₀)).trans
        (Finset.expect_const (T.side_nonempty hcd.symm) _)]

/-! ### The variance along an edge -/

/-- The variance $\operatorname{var}(u)$ of the distances from the leaves to a vertex $u$ of a tree
with edge lengths.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def varAt (u : T.V) : ℝ :=
  𝔼 i, (vdist T (T.leaf i).1 u - 𝔼 j, vdist T (T.leaf j).1 u) ^ 2

/-- **Unfolding the variance at a vertex.** For a vertex $u$ of a tree with edge lengths and leaf
set $L$, $\operatorname{var}(u)$ is the mean over $i \in L$ of $(d(i, u) - \bar d)^2$, where $d$ is
the path length and $\bar d$ the mean of the $d(j, u)$.

Source: derived here. -/
lemma varAt_def (u : T.V) :
    T.varAt u = 𝔼 i, (vdist T (T.leaf i).1 u - 𝔼 j, vdist T (T.leaf j).1 u) ^ 2 :=
  (rfl)

/-- The sum $S_T(u) = \sum_{i \in L} d(i, u)$ of the path lengths from all leaves to a vertex $u$ of
a tree with edge lengths.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def sumAll (u : T.V) : ℝ := ∑ i, vdist T (T.leaf i).1 u

/-- **Unfolding the sum of distances to a vertex.** For a vertex $u$ of a tree with edge lengths and
leaf set $L$, $S_T(u) = \sum_{i \in L} d(i, u)$, where $d$ is the path length.

Source: derived here. -/
lemma sumAll_def (u : T.V) : T.sumAll u = ∑ i, vdist T (T.leaf i).1 u :=
  (rfl)

/-- The sum $S_I(v) = \sum_{i} d(i, v)$ of the path lengths to $v$ from the leaves on the side of
$v$ of an edge $\{u, v\}$ of a tree with edge lengths (rooting the tree so that $u$ is the parent of
$v$, the leaves descending from $v$).

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Notations and
definitions)][mai2017minimum]. -/
noncomputable def sumIn (u v : T.V) : ℝ := ∑ i ∈ leafSide T u v, vdist T (T.leaf i).1 v

/-- **Unfolding the sum of distances beyond an edge.** For an edge $\{u, v\}$ of a tree with edge
lengths, $S_I(v)$ is the sum of the path lengths to $v$ from the leaves on the side of $v$.

Source: derived here. -/
lemma sumIn_def (u v : T.V) : T.sumIn u v = ∑ i ∈ leafSide T u v, vdist T (T.leaf i).1 v :=
  (rfl)

/-- **Quadratic variance on an edge.** Let $\{u, v\}$ be an edge of length $e_v$ of a tree with
positive edge lengths and $n$ leaves, let $|v|$ be the number of leaves on the side of $v$,
$S_I(v) = \sum_i d(i, v)$ over those leaves and $S_T(u) = \sum_{i \in L} d(i, u)$, where $d$ is the
path length. For the point $p$ at distance $x \in [0, e_v]$ from $u$,

$$\operatorname{var}(p) = (1 - \beta^2)\, x^2 + \Bigl(\alpha - \frac{2 S_T(u) \beta}{n}\Bigr) x +
\operatorname{var}(u),$$

where $\alpha = (2 S_T(u) - 4 (S_I(v) + |v| e_v))/n$, $\beta = 1 - 2|v|/n$ and $\operatorname{var}$
is the variance of the distances from the leaves.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Proposition 6, Eqs 4 and 5)][mai2017minimum]. -/
theorem var_eq_quadratic {u v : T.V} (huv : T.G.Adj u v) {x : ℝ} (hx0 : 0 ≤ x)
    (hxl : x ≤ T.len s(u, v)) :
    let n : ℝ := Fintype.card L
    let k : ℝ := (leafSide T u v).card
    let α := (2 * T.sumAll u - 4 * (T.sumIn u v + k * T.len s(u, v))) / n
    let β := 1 - 2 * k / n
    T.var ⟨u, v, huv, x, hx0, hxl⟩ = (1 - β ^ 2) * x ^ 2 + (α - 2 * T.sumAll u * β / n) * x +
      T.varAt u := by
  classical
  intro n k α β
  have hne : (Fintype.card L : ℝ) ≠ 0 := by
    have : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨(T.side_nonempty huv).choose⟩
    positivity
  have hfun : T.leafDist ⟨u, v, huv, x, hx0, hxl⟩ =
      fun i ↦ if i ∈ leafSide T u v then vdist T (T.leaf i).1 u - x
        else vdist T (T.leaf i).1 u + x := by
    funext i
    simp only [leafDist, dist]
    split_ifs with hi
    · exact T.toPoint_eq_sub huv ((T.mem_side huv).mp hi) hx0
    · rw [T.mem_side huv, not_lt] at hi
      have hlt : T.G.dist (T.leaf i).1 u < T.G.dist (T.leaf i).1 v := by
        rcases T.isTree.dist_eq_dist_add_one_of_adj (T.leaf i).1 huv with h | h <;> omega
      exact T.toPoint_eq_add huv hlt hxl
  have hin : ∑ i ∈ leafSide T u v, vdist T (T.leaf i).1 u = T.sumIn u v + k * T.len s(u, v) := by
    unfold sumIn
    rw [show k * T.len s(u, v) = ∑ i ∈ leafSide T u v, T.len s(u, v) by simp [k],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦
      T.vdist_eq_add_of_dist_lt huv ((T.mem_side huv).mp hi)
  have hall : ∑ i, vdist T (T.leaf i).1 u =
      (∑ i ∈ leafSide T u v, vdist T (T.leaf i).1 u) +
        ∑ i ∈ (leafSide T u v)ᶜ, vdist T (T.leaf i).1 u :=
    (Finset.sum_add_sum_compl _ _).symm
  change varOf (T.leafDist ⟨u, v, huv, x, hx0, hxl⟩) =
    _ + _ + varOf fun i ↦ vdist T (T.leaf i).1 u
  rw [hfun, varOf_shift _ _ _ hne]
  simp only [α, β, n, k, sumAll]
  rw [hall, hin]
  field_simp
  ring

/-- **The parabola on an edge opens upwards.** For an edge $\{u, v\}$ of a tree with positive edge
lengths and $n$ leaves, with $|v|$ leaves on the side of $v$, $\beta = 1 - 2|v|/n$ satisfies
$|\beta| < 1$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
after Eq 6)][mai2017minimum]. -/
lemma abs_beta_lt_one {u v : T.V} (huv : T.G.Adj u v) :
    |1 - 2 * ((leafSide T u v).card : ℝ) / Fintype.card L| < 1 := by
  classical
  have ha : (0 : ℝ) < (leafSide T u v).card := by exact_mod_cast (T.side_nonempty huv).card_pos
  have hb : (0 : ℝ) < (leafSide T v u).card := by exact_mod_cast (T.side_nonempty huv.symm).card_pos
  have hc : ((leafSide T v u).card : ℝ) = Fintype.card L - (leafSide T u v).card := by
    rw [← T.compl_side huv, Finset.card_compl]
    have := (leafSide T u v).card_le_univ
    push_cast [this]
    ring
  have hn : (0 : ℝ) < Fintype.card L := by linarith
  have h2 : 2 * ((leafSide T u v).card : ℝ) / Fintype.card L < 2 := by
    rw [div_lt_iff₀ hn]
    linarith
  have h0 : 0 < 2 * ((leafSide T u v).card : ℝ) / Fintype.card L := by positivity
  rw [abs_lt]
  constructor <;> linarith

/-- **Sums of distances across an edge.** For an edge $\{u, v\}$ of length $e_v$ of a tree with
positive edge lengths and $n$ leaves, with $|v|$ leaves on the side of $v$,
$S_T(v) = S_T(u) + (n - 2|v|)\, e_v$, where $S_T(w)$ is the sum of the path lengths from all
leaves to $w$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Eq 6)][mai2017minimum]. -/
lemma sumAll_adj {u v : T.V} (huv : T.G.Adj u v) :
    T.sumAll v = T.sumAll u + (Fintype.card L - 2 * (leafSide T u v).card) * T.len s(u, v) := by
  classical
  have h1 : ∀ i ∈ leafSide T u v, vdist T (T.leaf i).1 v = vdist T (T.leaf i).1 u - T.len s(u, v) :=
    fun i hi ↦ by rw [T.vdist_eq_add_of_dist_lt huv ((T.mem_side huv).mp hi)]; ring
  have h2 : ∀ i ∈ (leafSide T u v)ᶜ,
      vdist T (T.leaf i).1 v = vdist T (T.leaf i).1 u + T.len s(u, v) := fun i hi ↦ by
    rw [T.compl_side huv, T.mem_side huv.symm] at hi
    rw [T.vdist_eq_add_of_dist_lt huv.symm hi, Sym2.eq_swap]
  have hc : (((leafSide T u v)ᶜ).card : ℝ) = Fintype.card L - (leafSide T u v).card := by
    rw [Finset.card_compl]
    have := (leafSide T u v).card_le_univ
    push_cast [this]
    ring
  unfold sumAll
  rw [← Finset.sum_add_sum_compl (leafSide T u v), Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    ← Finset.sum_add_sum_compl (leafSide T u v) (fun i ↦ vdist T (T.leaf i).1 u),
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hc]
  ring

/-! ### Consequences for ultrametric trees -/

lemma var_nonneg (p : Point T) : 0 ≤ T.var p := by
  unfold var
  rw [Fintype.expect_eq_sum_div_card]
  positivity

/- In an ultrametric tree, the variance at the true root is zero. -/
lemma var_eq_zero_of_ultrametric {r : Point T} (hr : ∀ i j, T.leafDist r i = T.leafDist r j) :
    T.var r = 0 := by
  obtain ⟨i₀, -⟩ := T.side_nonempty r.adj
  have hn : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hmean : T.mean r = T.leafDist r i₀ := by
    unfold mean
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_congr rfl fun i _ ↦ hr i i₀, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  unfold var
  rw [hmean, Fintype.expect_eq_sum_div_card,
    Finset.sum_eq_zero fun i _ ↦ by rw [hr i i₀, sub_self]; ring, zero_div]

/-- **In an ultrametric tree, the true root is the unique minimum-variance point.** Let $r$ be a
point of a tree with positive edge lengths from which all leaves are at the same distance. Then a
point is a local MV if and only if it is $r$, and a global MV if and only if it is $r$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, Motivation for MV rooting, the
paragraph after Proposition 3)][mai2017minimum]. -/
theorem isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric {r : Point T}
    (hr : ∀ i j, T.leafDist r i = T.leafDist r j) (p : Point T) :
    (T.IsLocalMV p ↔ T.Same p r) ∧ (T.IsGlobalMV p ↔ T.Same p r) := by
  refine ⟨(T.isLocalMV_iff_isBalanced p).trans (T.isBalanced_iff_same_of_ultrametric hr p),
    ⟨fun hp ↦ (T.isBalanced_iff_same_of_ultrametric hr p).mp (T.isBalanced_of_isGlobalMV hp),
      fun h q ↦ ?_⟩⟩
  rw [T.var_congr h, T.var_eq_zero_of_ultrametric hr]
  exact T.var_nonneg q

/-- **Position of an interior local minimum-variance point on an edge.** Let $\{u, v\}$ be an edge
of length $e_v$ of a tree with positive edge lengths and $n$ leaves, let $|v|$ be the number of
leaves on the side of $v$, $S_I(v) = \sum_i d(i, v)$ over those leaves and
$S_T(u) = \sum_{i \in L} d(i, u)$, where $d$ is the path length, and let
$\alpha = (2 S_T(u) - 4 (S_I(v) + |v| e_v))/n$ and $\beta = 1 - 2|v|/n$. The variance at the
point at distance $x \in [0, e_v]$ from $u$ is $a x^2 + b x + \operatorname{var}(u)$ with
$a = 1 - \beta^2$ and $b = \alpha - 2 S_T(u) \beta / n$ (the quadratic variance on an edge). If the
point at distance $x$ with $0 < x < e_v$ is a local MV, then $x = -b/(2a)$, the vertex of the
parabola.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
the paragraph after Eq 6 and Eq 7)][mai2017minimum], which states that the minimizer of the
quadratic on an edge is a local MV only at $x = -b/(2a)$; the statement for every local MV inside
an edge is derived here. -/
theorem pos_eq_of_isLocalMV {u v : T.V} (huv : T.G.Adj u v) {x : ℝ} (hx0 : 0 < x)
    (hxl : x < T.len s(u, v)) (h : T.IsLocalMV ⟨u, v, huv, x, hx0.le, hxl.le⟩) :
    x = -((2 * T.sumAll u - 4 * (T.sumIn u v + (leafSide T u v).card * T.len s(u, v))) /
          Fintype.card L -
        2 * T.sumAll u * (1 - 2 * (leafSide T u v).card / Fintype.card L) / Fintype.card L) /
      (2 * (1 - (1 - 2 * ((leafSide T u v).card : ℝ) / Fintype.card L) ^ 2)) := by
  set a : ℝ := 1 - (1 - 2 * ((leafSide T u v).card : ℝ) / Fintype.card L) ^ 2 with ha_def
  set b : ℝ := (2 * T.sumAll u - 4 * (T.sumIn u v + (leafSide T u v).card * T.len s(u, v))) /
      Fintype.card L -
    2 * T.sumAll u * (1 - 2 * (leafSide T u v).card / Fintype.card L) / Fintype.card L with hb_def
  have hdir : T.IsDirection ⟨u, v, huv, x, hx0.le, hxl.le⟩ u v x :=
    ⟨huv, hx0.le, hxl, fun _ ↦ rfl⟩
  have hq : ∀ t ∈ Set.Icc 0 (T.len s(u, v) - x), T.varAlong u v x t =
      (a * x ^ 2 + b * x + T.varAt u) + (2 * a * x + b) * t + a * t ^ 2 := by
    intro t ht
    have hv := T.var_eq_quadratic huv (x := x + t) (by linarith [ht.1]) (by linarith [ht.2])
    simp only at hv
    have hva : T.varAlong u v x t =
        T.var ⟨u, v, huv, x + t, by linarith [ht.1], by linarith [ht.2]⟩ := rfl
    rw [hva, hv]
    ring
  have hd := (derivWithin_of_eq_quadratic (sub_pos.mpr hxl) hq).1
  have h0 := (h u v x hdir).1
  rw [hd] at h0
  have hβ := T.abs_beta_lt_one huv
  have ha : 0 < a := by
    rw [ha_def, sub_pos, sq_lt_one_iff_abs_lt_one]
    exact hβ
  field_simp
  linarith

/-! ### The MinVar rooting algorithm -/

/-- **Parent towards a root.** Let $r$ be a vertex of a tree with edge lengths. The parent $p(v)$ of
a vertex $v \ne r$ towards $r$ is the neighbour of $v$ on the path from $v$ to $r$; the parent of
$r$ is $r$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the parent $p(v)$ in the tree rooted at $r_T$)][mai2017minimum]. -/
noncomputable def parentTo (r v : T.V) : T.V :=
  if h : v = r then r else (SimpleGraph.exists_parent T.isTree.connected h).choose

omit [Fintype L] in
/-- **The parent of the root.** For a vertex $r$ of a tree with edge lengths, the parent $p(r)$ of
$r$ towards $r$ is $r$.

Source: derived here. -/
lemma parentTo_self (r : T.V) : T.parentTo r r = r := by
  simp [parentTo]

omit [Fintype L] in
/-- **The parent is a neighbour.** For vertices $v \ne r$ of a tree with edge lengths, $v$ is
adjacent to its parent $p(v)$ towards $r$.

Source: derived here. -/
lemma adj_parentTo {r v : T.V} (hv : v ≠ r) : T.G.Adj v (T.parentTo r v) := by
  rw [parentTo, dite_eq_right hv]
  exact (SimpleGraph.exists_parent T.isTree.connected hv).choose_spec.1

omit [Fintype L] in
/-- **The parent is one step closer to the root.** For vertices $v \ne r$ of a tree with edge
lengths, the number of edges from $r$ to $v$ is one more than the number of edges from $r$ to the
parent $p(v)$ of $v$ towards $r$.

Source: derived here. -/
lemma dist_parentTo {r v : T.V} (hv : v ≠ r) :
    T.G.dist r (T.parentTo r v) + 1 = T.G.dist r v := by
  rw [parentTo, dite_eq_right hv]
  exact (SimpleGraph.exists_parent T.isTree.connected hv).choose_spec.2

omit [Fintype L] in
/-- **The parent is the only neighbour closer to the root.** For vertices $v \ne r$ of a tree with
edge lengths, a neighbour $c$ of $v$ one edge closer to $r$ than $v$ is the parent $p(v)$ of $v$
towards $r$.

Source: derived here. -/
lemma parentTo_eq_of_adj {r v c : T.V} (hv : v ≠ r) (hc : T.G.Adj v c)
    (hd : T.G.dist r c + 1 = T.G.dist r v) : T.parentTo r v = c := by
  have h₁ := T.dist_parentTo hv
  rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := r) (v := v)] at h₁ hd
  exact T.eq_of_dist_add_one (T.adj_parentTo hv) hc h₁ hd

omit [Fintype L] in
private lemma dist_parentTo_lt {r v : T.V} (hv : v ≠ r) :
    T.G.dist r (T.parentTo r v) < T.G.dist r v := by
  have := T.dist_parentTo hv
  omega

/-- **Children towards a root.** For vertices $r$ and $u$ of a tree with edge lengths, the children
of $u$ towards $r$ are the vertices $v \ne r$ whose parent $p(v)$ towards $r$ is $u$, where $p(v)$
is the neighbour of $v$ on the path from $v$ to $r$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the children $c(u)$ of a node $u$)][mai2017minimum]. -/
noncomputable def childrenTo (r u : T.V) : Finset T.V :=
  Finset.univ.filter fun v ↦ v ≠ r ∧ T.parentTo r v = u

omit [Fintype L] in
/-- **The children are the neighbours one step farther from the root.** For vertices $r$, $u$ and
$v$ of a tree with edge lengths, $v$ is a child of $u$ towards $r$ exactly when $u$ and $v$ are
adjacent and $v$ is one edge farther from $r$ than $u$.

Source: derived here. -/
lemma mem_childrenTo {r u v : T.V} :
    v ∈ T.childrenTo r u ↔ T.G.Adj u v ∧ T.G.dist r v = T.G.dist r u + 1 := by
  simp only [childrenTo, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, rfl⟩
    exact ⟨(T.adj_parentTo hv).symm, (T.dist_parentTo hv).symm⟩
  · rintro ⟨hadj, hd⟩
    have hv : v ≠ r := by
      rintro rfl
      rw [SimpleGraph.dist_self] at hd
      omega
    exact ⟨hv, T.parentTo_eq_of_adj hv hadj.symm hd.symm⟩

omit [Fintype L] in
private lemma childrenTo_self (r : T.V) : T.childrenTo r r = T.G.neighborFinset r := by
  ext v
  rw [T.mem_childrenTo, SimpleGraph.mem_neighborFinset, SimpleGraph.dist_self, zero_add]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases T.isTree.dist_eq_dist_add_one_of_adj r h with h' | h'
  · rw [SimpleGraph.dist_self] at h'
    omega
  · rw [h', SimpleGraph.dist_self]

omit [Fintype L] in
private lemma childrenTo_of_ne {r u : T.V} (hu : u ≠ r) :
    T.childrenTo r u = (T.G.neighborFinset u).erase (T.parentTo r u) := by
  ext v
  rw [T.mem_childrenTo, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hadj, hd⟩
    refine ⟨fun h ↦ ?_, hadj⟩
    have := T.dist_parentTo hu
    rw [← h] at this
    omega
  · rintro ⟨hne, hadj⟩
    refine ⟨hadj, ?_⟩
    rcases T.isTree.dist_eq_dist_add_one_of_adj r hadj with h | h
    · exact absurd (T.parentTo_eq_of_adj hu hadj h.symm).symm hne
    · exact h

omit [Fintype L] in
private lemma dist_lt_card (r v : T.V) : T.G.dist r v < Fintype.card T.V := by
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist r v
  have h1 := p.bypass_isPath.length_lt
  have h2 := p.length_bypass_le_length
  have h3 := SimpleGraph.dist_le p.bypass
  omega

omit [Fintype L] in
private lemma card_sub_dist_lt {r u v : T.V} (hv : v ∈ T.childrenTo r u) :
    Fintype.card T.V - T.G.dist r v < Fintype.card T.V - T.G.dist r u := by
  have h1 := (T.mem_childrenTo.mp hv).2
  have h2 := T.dist_lt_card r v
  omega

/-- **Clade sizes, bottom-up.** Let $r$ be a vertex of a tree with edge lengths and leaf set $L$.
The clade size $|v|$ of a vertex $v$ is computed from the leaves up: it is the number of leaves at
$v$
($1$ or $0$) plus the sum of $|c|$ over the children $c$ of $v$ towards $r$, the neighbours of $v$
farther from $r$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the post-order traversal)][mai2017minimum]. -/
noncomputable def cladeSize (r v : T.V) : ℕ :=
  (Finset.univ.filter fun i ↦ (T.leaf i).1 = v).card +
    ∑ c ∈ (T.childrenTo r v).attach, cladeSize r c
termination_by Fintype.card T.V - T.G.dist r v
decreasing_by exact T.card_sub_dist_lt c.2

/-- **The recursion for clade sizes.** For vertices $r$ and $v$ of a tree with edge lengths and leaf
set $L$, the clade size $|v|$ computed from the leaves up towards $r$ is the number of leaves at $v$
plus the sum of $|c|$ over the children $c$ of $v$ towards $r$.

Source: derived here. -/
lemma cladeSize_eq (r v : T.V) :
    T.cladeSize r v = (Finset.univ.filter fun i ↦ (T.leaf i).1 = v).card +
      ∑ c ∈ T.childrenTo r v, T.cladeSize r c := by
  rw [cladeSize, Finset.sum_attach (T.childrenTo r v) (fun c ↦ T.cladeSize r c)]

/-- **Sums of distances below a vertex, bottom-up.** Let $r$ be a vertex of a tree with edge lengths
$e$. The sum $S_I(v)$ of a vertex $v$ is computed from the leaves up as the sum, over the children
$c$ of $v$ towards $r$, of $S_I(c) + e_c |c|$, where $e_c$ is the length of the edge $\{v, c\}$ and
$|c|$ the clade size of $c$ (`cladeSize`); it is $0$ when $v$ has no children.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the post-order traversal)][mai2017minimum]. -/
noncomputable def sumBelow (r v : T.V) : ℝ :=
  ∑ c ∈ (T.childrenTo r v).attach, (sumBelow r c + T.len s(v, c) * T.cladeSize r c)
termination_by Fintype.card T.V - T.G.dist r v
decreasing_by exact T.card_sub_dist_lt c.2

/-- **The recursion for the sums below a vertex.** For vertices $r$ and $v$ of a tree with edge
lengths $e$, the sum $S_I(v)$ computed from the leaves up towards $r$ is the sum, over the children
$c$ of $v$ towards $r$, of $S_I(c) + e_c |c|$, where $|c|$ is the clade size of $c$.

Source: derived here. -/
lemma sumBelow_eq (r v : T.V) :
    T.sumBelow r v =
      ∑ c ∈ T.childrenTo r v, (T.sumBelow r c + T.len s(v, c) * T.cladeSize r c) := by
  rw [sumBelow, Finset.sum_attach (T.childrenTo r v)
    (fun c ↦ T.sumBelow r c + T.len s(v, c) * T.cladeSize r c)]

/-- **Distances to the root, top-down.** Let $r$ be a vertex of a tree with edge lengths $e$. The
distance $d(v, r_T)$ of a vertex $v$ to the root $r_T = r$ is computed from the root down:
$d(r, r) = 0$ and $d(v, r) = d(p(v), r) + e_v$, where $p(v)$ is the parent of $v$ towards $r$ and
$e_v$ the length of the edge $\{p(v), v\}$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the first pre-order traversal)][mai2017minimum]. -/
noncomputable def rootDist (r v : T.V) : ℝ :=
  if _h : v = r then 0 else rootDist r (T.parentTo r v) + T.len s(T.parentTo r v, v)
termination_by T.G.dist r v
decreasing_by exact T.dist_parentTo_lt _h

omit [Fintype L] in
/-- **The distance of the root to itself.** For a vertex $r$ of a tree with edge lengths, the
distance $d(r, r)$ computed from the root down is $0$.

Source: derived here. -/
lemma rootDist_self (r : T.V) : T.rootDist r r = 0 := by
  rw [rootDist, dite_eq_left rfl]

omit [Fintype L] in
/-- **The recursion for distances to the root.** For vertices $v \ne r$ of a tree with edge lengths
$e$, the distance $d(v, r)$ computed from the root down is $d(p(v), r) + e_v$, where $p(v)$ is the
parent of $v$ towards $r$ and $e_v$ the length of the edge $\{p(v), v\}$.

Source: derived here. -/
lemma rootDist_of_ne {r v : T.V} (hv : v ≠ r) :
    T.rootDist r v = T.rootDist r (T.parentTo r v) + T.len s(T.parentTo r v, v) := by
  rw [rootDist, dite_eq_right hv]

/-- **The variance at the root.** Let $r$ be a vertex of a tree with edge lengths and leaf set $L$
with $n$ elements. The variance at the root is
$\frac1n \sum_{i \in L} \bigl(d(i, r) - \frac1n \sum_{j \in L} d(j, r)\bigr)^2$, where $d(i, r)$ is
the distance of leaf $i$ to $r$ computed from the root down (`rootDist`).

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the first pre-order traversal)][mai2017minimum]. -/
noncomputable def rootVariance (r : T.V) : ℝ :=
  𝔼 i, (T.rootDist r (T.leaf i).1 - 𝔼 j, T.rootDist r (T.leaf j).1) ^ 2

/-- **Unfolding the variance at the root.** For a vertex $r$ of a tree with edge lengths and leaf
set $L$, the variance at the root is the mean over $i \in L$ of the squared deviation of $d(i, r)$
from the mean of the $d(j, r)$, where $d(i, r)$ is computed from the root down.

Source: derived here. -/
lemma rootVariance_def (r : T.V) :
    T.rootVariance r = 𝔼 i, (T.rootDist r (T.leaf i).1 - 𝔼 j, T.rootDist r (T.leaf j).1) ^ 2 :=
  (rfl)

/-- **Sums of distances to all leaves, top-down.** Let $r$ be a vertex of a tree with edge lengths
$e$ and leaf set $L$ with $n$ elements. The sum $S_T(v)$ is computed from the root down:
$S_T(r) = S_I(r)$ and $S_T(v) = S_T(p(v)) + (n - 2|v|)\, e_v$, where $S_I$ is the sum below a vertex
(`sumBelow`), $p(v)$ the parent of $v$ towards $r$, $|v|$ its clade size (`cladeSize`) and $e_v$ the
length of the edge $\{p(v), v\}$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the second pre-order traversal, and Eq 6)][mai2017minimum]. -/
noncomputable def sumToTips (r v : T.V) : ℝ :=
  if h : v = r then T.sumBelow r r
  else sumToTips r (T.parentTo r v) +
    (Fintype.card L - 2 * T.cladeSize r v) * T.len s(T.parentTo r v, v)
termination_by T.G.dist r v
decreasing_by exact T.dist_parentTo_lt h

/-- **The sum to all leaves at the root.** For a vertex $r$ of a tree with edge lengths, the sum
$S_T(r)$ computed from the root down is the sum $S_I(r)$ below $r$.

Source: derived here. -/
lemma sumToTips_self (r : T.V) : T.sumToTips r r = T.sumBelow r r := by
  rw [sumToTips, dite_eq_left rfl]

/-- **The recursion for sums to all leaves.** For vertices $v \ne r$ of a tree with edge lengths
$e$ and leaf set $L$ with $n$ elements, the sum $S_T(v)$ computed from the root down is
$S_T(p(v)) + (n - 2|v|)\, e_v$, where $p(v)$ is the parent of $v$ towards $r$, $|v|$ its clade size
and $e_v$ the length of the edge $\{p(v), v\}$.

Source: derived here. -/
lemma sumToTips_of_ne {r v : T.V} (hv : v ≠ r) :
    T.sumToTips r v = T.sumToTips r (T.parentTo r v) +
      (Fintype.card L - 2 * T.cladeSize r v) * T.len s(T.parentTo r v, v) := by
  rw [sumToTips, dite_eq_right hv]

/-- **The leading coefficient on an edge.** Let $r$ be a vertex of a tree with edge lengths and leaf
set $L$ with $n$ elements, and $v \ne r$ a vertex with clade size $|v|$ (`cladeSize`). The leading
coefficient of the variance on the edge from the parent $p(v)$ of $v$ towards $r$ to $v$ is
$a = 1 - \beta^2$ with $\beta = 1 - 2|v|/n$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Eqs 4 and 5)][mai2017minimum]. -/
noncomputable def coeffA (r v : T.V) : ℝ :=
  1 - (1 - 2 * (T.cladeSize r v : ℝ) / Fintype.card L) ^ 2

/-- **Unfolding the leading coefficient.** For vertices $r$ and $v$ of a tree with edge lengths and
leaf set $L$ with $n$ elements, the leading coefficient on the edge to $v$ is
$1 - (1 - 2|v|/n)^2$, where $|v|$ is the clade size of $v$ towards $r$.

Source: derived here. -/
lemma coeffA_def (r v : T.V) :
    T.coeffA r v = 1 - (1 - 2 * (T.cladeSize r v : ℝ) / Fintype.card L) ^ 2 :=
  (rfl)

/-- **The linear coefficient on an edge.** Let $r$ be a vertex of a tree with edge lengths $e$ and
leaf set $L$ with $n$ elements, and $v \ne r$ a vertex with parent $u = p(v)$ towards $r$. With the
clade size $|v|$ (`cladeSize`), the sum $S_I(v)$ below $v$ (`sumBelow`) and the sum $S_T(u)$ to all
leaves (`sumToTips`), the linear coefficient of the variance on the edge $\{u, v\}$ of length $e_v$
is $b = \alpha - 2 S_T(u) \beta / n$, where $\alpha = (2 S_T(u) - 4 (S_I(v) + |v| e_v))/n$ and
$\beta = 1 - 2|v|/n$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Eqs 4 and 5)][mai2017minimum]. -/
noncomputable def coeffB (r v : T.V) : ℝ :=
  (2 * T.sumToTips r (T.parentTo r v) -
      4 * (T.sumBelow r v + T.cladeSize r v * T.len s(T.parentTo r v, v))) / Fintype.card L -
    2 * T.sumToTips r (T.parentTo r v) * (1 - 2 * (T.cladeSize r v : ℝ) / Fintype.card L) /
      Fintype.card L

/-- **Unfolding the linear coefficient.** For vertices $r$ and $v$ of a tree with edge lengths $e$
and leaf set $L$ with $n$ elements, with $u = p(v)$ the parent of $v$ towards $r$, the linear
coefficient on the edge to $v$ is
$(2 S_T(u) - 4 (S_I(v) + |v| e_v))/n - 2 S_T(u) (1 - 2|v|/n)/n$, from the clade size $|v|$, the
sum $S_I(v)$ below $v$ and the sum $S_T(u)$ to all leaves.

Source: derived here. -/
lemma coeffB_def (r v : T.V) :
    T.coeffB r v = (2 * T.sumToTips r (T.parentTo r v) -
        4 * (T.sumBelow r v + T.cladeSize r v * T.len s(T.parentTo r v, v))) / Fintype.card L -
      2 * T.sumToTips r (T.parentTo r v) * (1 - 2 * (T.cladeSize r v : ℝ) / Fintype.card L) /
        Fintype.card L :=
  (rfl)

/-- **Variances at the vertices, top-down.** Let $r$ be a vertex of a tree with edge lengths $e$.
The variance $\operatorname{var}(v)$ at a vertex $v$ is computed from the root down: at $r$ it is
the variance at the root (`rootVariance`), and at $v \ne r$ it is
$a e_v^2 + b e_v + \operatorname{var}(p(v))$, where $p(v)$ is the parent of $v$ towards $r$, $e_v$
the length of the edge $\{p(v), v\}$, and $a$ and $b$ the coefficients of that edge (`coeffA`,
`coeffB`).

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the second pre-order traversal, and Eq 4)][mai2017minimum]. -/
noncomputable def varTop (r v : T.V) : ℝ :=
  if h : v = r then T.rootVariance r
  else T.coeffA r v * T.len s(T.parentTo r v, v) ^ 2 +
    T.coeffB r v * T.len s(T.parentTo r v, v) + varTop r (T.parentTo r v)
termination_by T.G.dist r v
decreasing_by exact T.dist_parentTo_lt h

/-- **The variance at the root, top-down.** For a vertex $r$ of a tree with edge lengths, the
variance at $r$ computed from the root down is the variance at the root (`rootVariance`).

Source: derived here. -/
lemma varTop_self (r : T.V) : T.varTop r r = T.rootVariance r := by
  rw [varTop, dite_eq_left rfl]

/-- **The recursion for the variances at the vertices.** For vertices $v \ne r$ of a tree with edge
lengths $e$, the variance at $v$ computed from the root down is
$a e_v^2 + b e_v + \operatorname{var}(p(v))$, where $p(v)$ is the parent of $v$ towards $r$, $e_v$
the length of the edge $\{p(v), v\}$, and $a$ and $b$ its coefficients.

Source: derived here. -/
lemma varTop_of_ne {r v : T.V} (hv : v ≠ r) :
    T.varTop r v = T.coeffA r v * T.len s(T.parentTo r v, v) ^ 2 +
      T.coeffB r v * T.len s(T.parentTo r v, v) + T.varTop r (T.parentTo r v) := by
  rw [varTop, dite_eq_right hv]

/-- **The variance along an edge, from the traversals.** Let $r$ be a vertex of a tree with edge
lengths and $v \ne r$ a vertex with parent $p(v)$ towards $r$. For a real number $x$, the variance
computed for the point at distance $x$ from $p(v)$ on the edge $\{p(v), v\}$ is
$a x^2 + b x + \operatorname{var}(p(v))$, from the coefficients $a$ and $b$ of the edge (`coeffA`,
`coeffB`) and the variance $\operatorname{var}(p(v))$ computed from the root down (`varTop`).

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Eq 4)][mai2017minimum]. -/
noncomputable def edgeVar (r v : T.V) (x : ℝ) : ℝ :=
  T.coeffA r v * x ^ 2 + T.coeffB r v * x + T.varTop r (T.parentTo r v)

/-- **Unfolding the variance along an edge.** For vertices $r$ and $v$ of a tree with edge lengths
and a real number $x$, the variance computed for the point at distance $x$ from $p(v)$ on the edge
to $v$ is $a x^2 + b x + \operatorname{var}(p(v))$.

Source: derived here. -/
lemma edgeVar_def (r v : T.V) (x : ℝ) :
    T.edgeVar r v x = T.coeffA r v * x ^ 2 + T.coeffB r v * x + T.varTop r (T.parentTo r v) :=
  (rfl)

/-- **The best position on an edge.** Let $r$ be a vertex of a tree with edge lengths and $v \ne r$
a vertex with parent $p(v)$ towards $r$; let $e_v$ be the length of the edge $\{p(v), v\}$, $a$ and
$b$ its coefficients (`coeffA`, `coeffB`) and $q(x)$ the variance computed for the point at distance
$x$ from $p(v)$ (`edgeVar`). The best position is $x^* = -b/(2a)$ when $-b/(2a) \in [0, e_v]$, and
otherwise the end $x^* \in \{0, e_v\}$ with the smaller $q(x^*)$, $0$ on a tie.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Eq 7)][mai2017minimum]. -/
noncomputable def optimalPosition (r v : T.V) : ℝ :=
  if 0 ≤ -T.coeffB r v / (2 * T.coeffA r v) ∧
      -T.coeffB r v / (2 * T.coeffA r v) ≤ T.len s(T.parentTo r v, v) then
    -T.coeffB r v / (2 * T.coeffA r v)
  else if T.edgeVar r v 0 ≤ T.edgeVar r v (T.len s(T.parentTo r v, v)) then 0
  else T.len s(T.parentTo r v, v)

/-- **Unfolding the best position on an edge.** For vertices $r$ and $v$ of a tree with edge
lengths, with $e_v$ the length of the edge to $v$, $a$ and $b$ its coefficients and $q$ the
variance computed along it, the best position is $-b/(2a)$ if it lies in $[0, e_v]$, else $0$ if
$q(0) \le q(e_v)$, else $e_v$.

Source: derived here. -/
lemma optimalPosition_def (r v : T.V) :
    T.optimalPosition r v =
      if 0 ≤ -T.coeffB r v / (2 * T.coeffA r v) ∧
          -T.coeffB r v / (2 * T.coeffA r v) ≤ T.len s(T.parentTo r v, v) then
        -T.coeffB r v / (2 * T.coeffA r v)
      else if T.edgeVar r v 0 ≤ T.edgeVar r v (T.len s(T.parentTo r v, v)) then 0
      else T.len s(T.parentTo r v, v) :=
  (rfl)

/-- **The smallest variance on an edge.** Let $r$ be a vertex of a tree with edge lengths and
$v \ne r$ a vertex with parent $p(v)$ towards $r$. The smallest variance on the edge from $p(v)$ to
$v$ is $q(x^*)$, where $q$ is the variance computed along the edge (`edgeVar`) and $x^*$ the best
position
(`optimalPosition`).

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1, the second pre-order traversal)][mai2017minimum]. -/
noncomputable def edgeMinVar (r v : T.V) : ℝ := T.edgeVar r v (T.optimalPosition r v)

/-- **Unfolding the smallest variance on an edge.** For vertices $r$ and $v \ne r$ of a tree with
edge lengths, the smallest variance on the edge from the parent $p(v)$ of $v$ towards $r$ to $v$ is
the variance computed at the best position.

Source: derived here. -/
lemma edgeMinVar_def (r v : T.V) : T.edgeMinVar r v = T.edgeVar r v (T.optimalPosition r v) :=
  (rfl)

/- The sums over the side of `v` of an edge `{u, v}`: the leaves at `v` and the sides of the other
neighbours of `v`. -/
private lemma sum_side_eq {u v : T.V} (huv : T.G.Adj u v) (g : L → ℝ) :
    ∑ i ∈ leafSide T u v, g i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ (T.leaf i).1 = v), g i +
        ∑ c ∈ (T.G.neighborFinset v).erase u, ∑ i ∈ leafSide T v c, g i := by
  classical
  have h1 := T.sum_sides v g
  have hu : u ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm
  rw [← Finset.add_sum_erase _ _ hu, ← T.compl_side huv] at h1
  have h2 := Finset.sum_add_sum_compl (leafSide T u v) g
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ (T.leaf i).1 = v) g
  simp only [ne_eq] at h1
  linarith

/- One child's term in the bottom-up sums. -/
private lemma child_term_eq {v c : T.V} (hvc : T.G.Adj v c) {k s : ℝ}
    (hk : k = (leafSide T v c).card) (hs : s = T.sumIn v c) :
    s + T.len s(v, c) * k = ∑ i ∈ leafSide T v c, vdist T (T.leaf i).1 v := by
  rw [hk, hs, sumIn, Finset.sum_congr rfl fun i hi ↦
    T.vdist_eq_add_of_dist_lt hvc ((T.mem_side hvc).mp hi), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

/- The bottom-up traversal computes the clade sizes and the sums below the vertices. -/
private lemma below_eq (r : T.V) : ∀ v, v ≠ r →
    (T.cladeSize r v : ℝ) = (leafSide T (T.parentTo r v) v).card ∧
      T.sumBelow r v = T.sumIn (T.parentTo r v) v := by
  classical
  suffices h : ∀ n, ∀ v, Fintype.card T.V - T.G.dist r v = n → v ≠ r →
      (T.cladeSize r v : ℝ) = (leafSide T (T.parentTo r v) v).card ∧
        T.sumBelow r v = T.sumIn (T.parentTo r v) v from fun v hv ↦ h _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hv
    have hadj : T.G.Adj (T.parentTo r v) v := (T.adj_parentTo hv).symm
    have IH : ∀ c ∈ T.childrenTo r v, (T.cladeSize r c : ℝ) = (leafSide T v c).card ∧
        T.sumBelow r c = T.sumIn v c := by
      intro c hc
      have hc' := hc
      simp only [childrenTo, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      have := ih _ (hn ▸ T.card_sub_dist_lt hc) c rfl hc'.1
      rwa [hc'.2] at this
    constructor
    · rw [T.cladeSize_eq, Nat.cast_add, Nat.cast_sum,
        Finset.sum_congr rfl fun c hc ↦ (IH c hc).1, T.childrenTo_of_ne hv]
      have := T.sum_side_eq hadj fun _ ↦ (1 : ℝ)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      rw [this]
    · rw [T.sumBelow_eq, sumIn, T.sum_side_eq hadj]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ (T.leaf i).1 = v), vdist T (T.leaf i).1 v = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, cost_self]
      rw [h0, zero_add, ← T.childrenTo_of_ne hv]
      exact Finset.sum_congr rfl fun c hc ↦
        T.child_term_eq (T.mem_childrenTo.mp hc).1 (IH c hc).1 (IH c hc).2

private lemma sumBelow_self (r : T.V) : T.sumBelow r r = T.sumAll r := by
  classical
  rw [T.sumBelow_eq, T.childrenTo_self, sumAll]
  have hc : ∀ c ∈ T.G.neighborFinset r, T.sumBelow r c + T.len s(r, c) * T.cladeSize r c =
      ∑ i ∈ leafSide T r c, vdist T (T.leaf i).1 r := by
    intro c hc
    have hcr : T.G.Adj r c := (SimpleGraph.mem_neighborFinset _ _ _).mp hc
    have hc' : c ∈ T.childrenTo r r := by rwa [T.childrenTo_self]
    have hp : T.parentTo r c = r := by
      simp only [childrenTo, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      exact hc'.2
    have hne : c ≠ r := hcr.ne.symm
    obtain ⟨h1, h2⟩ := T.below_eq r c hne
    rw [hp] at h1 h2
    exact T.child_term_eq hcr h1 h2
  rw [Finset.sum_congr rfl hc, T.sum_sides r]
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ (T.leaf i).1 = r)
    (fun i ↦ vdist T (T.leaf i).1 r)
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ (T.leaf i).1 = r), vdist T (T.leaf i).1 r = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, cost_self]
  simp only [ne_eq]
  linarith

omit [Fintype L] in
private lemma rootDist_eq (r v : T.V) : T.rootDist r v = vdist T v r := by
  suffices h : ∀ n, ∀ v, T.G.dist r v = n → T.rootDist r v = vdist T v r from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn
    by_cases hv : v = r
    · subst hv
      rw [T.rootDist_self, cost_self]
    · rw [T.rootDist_of_ne hv, ih _ (hn ▸ T.dist_parentTo_lt hv) _ rfl,
        cost_comm _ _ _ (T.parentTo r v), cost_comm _ _ _ v,
        T.vdist_eq_add_of_dist_lt (T.adj_parentTo hv) (T.dist_parentTo_lt hv), Sym2.eq_swap]

private lemma sumToTips_eq (r v : T.V) : T.sumToTips r v = T.sumAll v := by
  suffices h : ∀ n, ∀ v, T.G.dist r v = n → T.sumToTips r v = T.sumAll v from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn
    by_cases hv : v = r
    · subst hv
      rw [T.sumToTips_self, T.sumBelow_self]
    · rw [T.sumToTips_of_ne hv, ih _ (hn ▸ T.dist_parentTo_lt hv) _ rfl,
        (T.below_eq r v hv).1, T.sumAll_adj (T.adj_parentTo hv).symm]

/- The point at the end `v` of an edge from `u` has the variance at `v`. -/
private lemma var_len_eq {u v : T.V} (huv : T.G.Adj u v) (h0 : 0 ≤ T.len s(u, v)) :
    T.var ⟨u, v, huv, T.len s(u, v), h0, le_rfl⟩ = T.varAt v := by
  have hl : T.leafDist ⟨u, v, huv, T.len s(u, v), h0, le_rfl⟩ =
      fun i ↦ vdist T (T.leaf i).1 v := funext fun i ↦ T.toPoint_len huv _
  simp only [var, mean, hl, varAt]

private lemma edgeVar_eq_var {r v : T.V} (hv : v ≠ r) {x : ℝ} (hx0 : 0 ≤ x)
    (hxl : x ≤ T.len s(T.parentTo r v, v)) (hvar : T.varTop r (T.parentTo r v) =
      T.varAt (T.parentTo r v)) :
    T.edgeVar r v x = T.var ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, x, hx0, hxl⟩ := by
  rw [T.var_eq_quadratic (T.adj_parentTo hv).symm hx0 hxl, edgeVar, coeffA, coeffB, hvar,
    T.sumToTips_eq, (T.below_eq r v hv).1, (T.below_eq r v hv).2]

private lemma varTop_eq (r v : T.V) : T.varTop r v = T.varAt v := by
  suffices h : ∀ n, ∀ v, T.G.dist r v = n → T.varTop r v = T.varAt v from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn
    by_cases hv : v = r
    · subst hv
      rw [T.varTop_self, rootVariance]
      simp only [T.rootDist_eq, varAt]
    · have hp := ih _ (hn ▸ T.dist_parentTo_lt hv) _ rfl
      have h0 : 0 ≤ T.len s(T.parentTo r v, v) :=
        (T.len_pos_of_adj (T.adj_parentTo hv).symm).le
      have := T.edgeVar_eq_var hv h0 le_rfl hp
      rw [edgeVar] at this
      rw [T.varTop_of_ne hv, this, T.var_len_eq]

private lemma coeffA_pos {r v : T.V} (hv : v ≠ r) : 0 < T.coeffA r v := by
  have h := T.abs_beta_lt_one (T.adj_parentTo hv).symm
  rw [coeffA, (T.below_eq r v hv).1]
  exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h)

/-- **The best position is not before the parent.** For vertices $v \ne r$ of a tree with positive
edge lengths, the best position $x^*$ on the edge from the parent $p(v)$ of $v$ towards $r$ to $v$
satisfies $0 \le x^*$.

Source: derived here. -/
lemma optimalPosition_nonneg {r v : T.V} (hv : v ≠ r) : 0 ≤ T.optimalPosition r v := by
  have he := (T.len_pos_of_adj (T.adj_parentTo hv).symm).le
  rw [optimalPosition]
  split_ifs with h1 h2
  · exact h1.1
  · exact le_rfl
  · exact he

/-- **The best position is not beyond the edge.** For vertices $v \ne r$ of a tree with positive
edge lengths, the best position $x^*$ on the edge from the parent $p(v)$ of $v$ towards $r$ to $v$
satisfies $x^* \le e_v$, where $e_v$ is the length of that edge.

Source: derived here. -/
lemma optimalPosition_le {r v : T.V} (hv : v ≠ r) :
    T.optimalPosition r v ≤ T.len s(T.parentTo r v, v) := by
  have he := (T.len_pos_of_adj (T.adj_parentTo hv).symm).le
  rw [optimalPosition]
  split_ifs with h1 h2
  · exact h1.2
  · exact he
  · exact le_rfl

/- On `[0, e]`, a convex quadratic whose vertex lies outside `[0, e]` is at least its smaller value
at the ends. -/
private lemma quad_ge_min {a b c e x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxe : x ≤ e)
    (h : ¬ (0 ≤ -b / (2 * a) ∧ -b / (2 * a) ≤ e)) :
    min (a * 0 ^ 2 + b * 0 + c) (a * e ^ 2 + b * e + c) ≤ a * x ^ 2 + b * x + c := by
  have h2a : 0 < 2 * a := by positivity
  rcases not_and_or.mp h with h | h
  · have hb : 0 < b := by
      have := (div_lt_iff₀ h2a).mp (not_le.mp h)
      linarith
    apply min_le_of_left_le
    have h1 : 0 ≤ a * x ^ 2 := by positivity
    have h2 : 0 ≤ b * x := mul_nonneg hb.le hx0
    nlinarith
  · have he : e * (2 * a) < -b := (lt_div_iff₀ h2a).mp (not_le.mp h)
    have hax : a * x ≤ a * e := mul_le_mul_of_nonneg_left hxe ha.le
    have hneg : 0 ≤ -(a * (x + e) + b) := by nlinarith
    apply min_le_of_right_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hxe) hneg]

private lemma edgeMinVar_le {r v : T.V} (hv : v ≠ r) {x : ℝ} (hx0 : 0 ≤ x)
    (hxl : x ≤ T.len s(T.parentTo r v, v)) : T.edgeMinVar r v ≤ T.edgeVar r v x := by
  have ha := T.coeffA_pos hv
  rw [edgeMinVar, optimalPosition]
  by_cases h1 : 0 ≤ -T.coeffB r v / (2 * T.coeffA r v) ∧
      -T.coeffB r v / (2 * T.coeffA r v) ≤ T.len s(T.parentTo r v, v)
  · rw [ite_eq_left h1]
    simp only [edgeVar]
    set a := T.coeffA r v
    set b := T.coeffB r v
    have key : a * x ^ 2 + b * x - (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a))) =
        a * (x + b / (2 * a)) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg ha.le (sq_nonneg (x + b / (2 * a)))]
  · rw [ite_eq_right h1]
    have hq := quad_ge_min (c := T.varTop r (T.parentTo r v)) ha hx0 hxl h1
    by_cases h2 : T.edgeVar r v 0 ≤ T.edgeVar r v (T.len s(T.parentTo r v, v))
    · rw [ite_eq_left h2]
      simp only [edgeVar] at h2 ⊢
      rwa [min_eq_left h2] at hq
    · rw [ite_eq_right h2]
      simp only [edgeVar] at h2 ⊢
      rwa [min_eq_right (le_of_lt (not_le.mp h2))] at hq

omit [Fintype L] in
/- Every point lies on the edge from the parent of some vertex `w ≠ r` to `w`. -/
private lemma exists_same_edge (r : T.V) (q : Point T) :
    ∃ w, ∃ hw : w ≠ r, ∃ x, ∃ (hx0 : 0 ≤ x) (hxl : x ≤ T.len s(T.parentTo r w, w)),
      T.Same q ⟨T.parentTo r w, w, (T.adj_parentTo hw).symm, x, hx0, hxl⟩ := by
  obtain ⟨a, b, hab, s, hs0, hsl⟩ := q
  rcases T.isTree.dist_eq_dist_add_one_of_adj r hab with h | h
  · have ha : a ≠ r := by
      rintro rfl
      rw [SimpleGraph.dist_self] at h
      omega
    have hp : T.parentTo r a = b := T.parentTo_eq_of_adj ha hab h.symm
    refine ⟨a, ha, T.len s(T.parentTo r a, a) - s, ?_, ?_, fun z ↦ ?_⟩
    · rw [hp, Sym2.eq_swap]
      linarith
    · linarith
    · change T.toPoint z a b s = T.toPoint z (T.parentTo r a) a (T.len s(T.parentTo r a, a) - s)
      rw [hp, Sym2.eq_swap (a := b), T.toPoint_swap]
  · have hb : b ≠ r := by
      rintro rfl
      rw [SimpleGraph.dist_self] at h
      omega
    have hp : T.parentTo r b = a := T.parentTo_eq_of_adj hb hab.symm h.symm
    refine ⟨b, hb, s, hs0, by rw [hp]; exact hsl, fun z ↦ ?_⟩
    change T.toPoint z a b s = T.toPoint z (T.parentTo r b) b s
    rw [hp]

/-- **The MinVar rooting algorithm finds the global MV.** Let $r$ be a vertex of a tree
with positive edge lengths and leaf set $L$ with $n \ge 1$ elements, rooted at $r$. The algorithm
traverses the tree three times: from the root down it computes the distances $d(v, r)$
(`rootDist`) and the variance at $r$ (`rootVariance`); from the leaves up, the clade sizes $|v|$
(`cladeSize`) and the sums $S_I(v)$ (`sumBelow`); and from the root down again, the sums $S_T(v)$
(`sumToTips`), the variances at the vertices (`varTop`), and, for each vertex $v \ne r$, the best
position $x^*$ on the edge from the parent $p(v)$ of $v$ to $v$ (`optimalPosition`) and the variance
$q(x^*)$ computed there (`edgeMinVar`). Then some vertex $v \ne r$ has the smallest $q(x^*)$, and
for every such $v$ the point at distance $x^*$ from $p(v)$ on the edge $\{p(v), v\}$ is a global MV
(it minimizes the variance of the distances from the leaves over all points), and its variance is
$q(x^*)$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods, The MV rooting algorithm,
Algorithm 1 and Theorem 1)][mai2017minimum], stated there for trees in which every internal node
of a rooting has at least two children; the trees here may have vertices of any degree. -/
theorem minVarRoot_isGlobalMV [Nonempty L] (r : T.V) :
    (∃ v, v ≠ r ∧ ∀ w, w ≠ r → T.edgeMinVar r v ≤ T.edgeMinVar r w) ∧
    ∀ v (hv : v ≠ r), (∀ w, w ≠ r → T.edgeMinVar r v ≤ T.edgeMinVar r w) →
      T.IsGlobalMV ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, T.optimalPosition r v,
        T.optimalPosition_nonneg hv, T.optimalPosition_le hv⟩ ∧
      T.var ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, T.optimalPosition r v,
        T.optimalPosition_nonneg hv, T.optimalPosition_le hv⟩ = T.edgeMinVar r v := by
  constructor
  · have hne : (Finset.univ.erase r).Nonempty := by
      obtain ⟨i⟩ := ‹Nonempty L›
      have hdeg : 0 < T.G.degree (T.leaf i).1 := by rw [(T.leaf i).2]; exact one_pos
      obtain ⟨c, hc⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).mp hdeg
      by_cases hl : (T.leaf i).1 = r
      · exact ⟨c, Finset.mem_erase.mpr ⟨fun h ↦ hc.ne (hl.trans h.symm), Finset.mem_univ _⟩⟩
      · exact ⟨_, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (Finset.univ.erase r) (T.edgeMinVar r) hne
    exact ⟨v, (Finset.mem_erase.mp hv).1,
      fun w hw ↦ hmin w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)⟩
  · intro v hv hmin
    have hvar : T.var ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, T.optimalPosition r v,
        T.optimalPosition_nonneg hv, T.optimalPosition_le hv⟩ = T.edgeMinVar r v := by
      rw [edgeMinVar, T.edgeVar_eq_var hv (T.optimalPosition_nonneg hv) (T.optimalPosition_le hv)
        (T.varTop_eq r _)]
    refine ⟨fun q ↦ ?_, hvar⟩
    obtain ⟨w, hw, x, hx0, hxl, hq⟩ := T.exists_same_edge r q
    rw [hvar, T.var_congr hq, ← T.edgeVar_eq_var hw hx0 hxl (T.varTop_eq r _)]
    exact (hmin w hw).trans (T.edgeMinVar_le hw hx0 hxl)

/-! ### Input and output of a program for the algorithm -/

/-- **Parent-first numbering.** Let $r$ be a vertex of a tree with edge lengths with $m$ vertices. A
numbering $\sigma$ of the vertices by $0, \dots, m - 1$ is parent-first for $r$ when $\sigma(r) = 0$
and every vertex $v \ne r$ comes after its parent $p(v)$ towards $r$: $\sigma(p(v)) < \sigma(v)$.

Source: derived here. -/
def IsParentFirst (r : T.V) (σ : T.V ≃ Fin (Fintype.card T.V)) : Prop :=
  (σ r : ℕ) = 0 ∧ ∀ v, v ≠ r → σ (T.parentTo r v) < σ v

omit [Fintype L] in
/-- **Unfolding parent-first numberings.** A numbering $\sigma$ of the vertices of a tree with edge
lengths is parent-first for a vertex $r$ exactly when $\sigma(r) = 0$ and
$\sigma(p(v)) < \sigma(v)$ for every vertex $v \ne r$, where $p(v)$ is the parent of $v$ towards
$r$.

Source: derived here. -/
lemma isParentFirst_iff {r : T.V} {σ : T.V ≃ Fin (Fintype.card T.V)} :
    T.IsParentFirst r σ ↔ (σ r : ℕ) = 0 ∧ ∀ v, v ≠ r → σ (T.parentTo r v) < σ v :=
  Iff.rfl

/-- **Input memory of the MinVar program.** Let $r$ be a vertex of a tree with edge lengths with $m$
vertices and $\sigma$ a numbering of its vertices by $0, \dots, m - 1$. The input memory holds $m$
in word $0$ and, for each vertex $v$ with number $k = \sigma(v)$, the number $\sigma(p(v))$ of its
parent $p(v)$ towards $r$ in word $3k + 1$, the length of the edge $\{p(v), v\}$ in word $3k + 2$
($0$ for $v = r$, whose parent is $r$), and $1$ in word $3k + 3$ if $v$ is a leaf (a vertex of
degree one) and $0$ otherwise; every other word holds $0$.

Source: derived here. -/
noncomputable def minVarInput (r : T.V) (σ : T.V ≃ Fin (Fintype.card T.V)) (a : ℕ) : ℝ :=
  if a = 0 then (Fintype.card T.V : ℝ)
  else if h : (a - 1) / 3 < Fintype.card T.V then
    if (a - 1) % 3 = 0 then ((σ (T.parentTo r (σ.symm ⟨(a - 1) / 3, h⟩)) : ℕ) : ℝ)
    else if (a - 1) % 3 = 1 then
      (if σ.symm ⟨(a - 1) / 3, h⟩ = r then 0
        else T.len s(T.parentTo r (σ.symm ⟨(a - 1) / 3, h⟩), σ.symm ⟨(a - 1) / 3, h⟩))
    else if T.G.degree (σ.symm ⟨(a - 1) / 3, h⟩) = 1 then 1 else 0
  else 0

omit [Fintype L] in
/-- **Unfolding the input memory.** For a vertex $r$ of a tree with edge lengths with $m$ vertices,
a numbering $\sigma$ of the vertices and a word address $a$, word $a$ of the input memory is $m$ if
$a = 0$; for $a = 3k + j + 1$ with $k < m$ and $j \in \{0, 1, 2\}$ and $v = \sigma^{-1}(k)$, it is
$\sigma(p(v))$ if $j = 0$, the length of the edge $\{p(v), v\}$ ($0$ for $v = r$) if $j = 1$, and
$1$ or $0$ as $v$ has degree one or not if $j = 2$; and it is $0$ otherwise.

Source: derived here. -/
lemma minVarInput_def (r : T.V) (σ : T.V ≃ Fin (Fintype.card T.V)) (a : ℕ) :
    T.minVarInput r σ a =
      if a = 0 then (Fintype.card T.V : ℝ)
      else if h : (a - 1) / 3 < Fintype.card T.V then
        if (a - 1) % 3 = 0 then ((σ (T.parentTo r (σ.symm ⟨(a - 1) / 3, h⟩)) : ℕ) : ℝ)
        else if (a - 1) % 3 = 1 then
          (if σ.symm ⟨(a - 1) / 3, h⟩ = r then 0
            else T.len s(T.parentTo r (σ.symm ⟨(a - 1) / 3, h⟩), σ.symm ⟨(a - 1) / 3, h⟩))
        else if T.G.degree (σ.symm ⟨(a - 1) / 3, h⟩) = 1 then 1 else 0
      else 0 :=
  (rfl)

/-- **Outputs of the MinVar program.** Let $r$ be a vertex of a tree with edge lengths and leaf set
$L$, and $\sigma$ a numbering of its vertices. A memory is a correct output when word $0$ holds the
number $\sigma(v)$ of a vertex $v \ne r$, word $1$ a position $x$ with $0 \le x \le e_v$, where
$e_v$ is the length of the edge from the parent $p(v)$ of $v$ towards $r$ to $v$, and word $2$ a
real number $q$, such that the point at distance $x$ from $p(v)$ on that edge is a global MV (it
minimizes the variance of the distances from the leaves over all points) and $q$ is its variance.

Source: derived here. -/
def MinVarOutputs (r : T.V) (σ : T.V ≃ Fin (Fintype.card T.V)) (mem : ℕ → ℝ) : Prop :=
  ∃ v, ∃ hv : v ≠ r, mem 0 = (σ v : ℕ) ∧
    ∃ (hx0 : 0 ≤ mem 1) (hxl : mem 1 ≤ T.len s(T.parentTo r v, v)),
      T.IsGlobalMV ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, mem 1, hx0, hxl⟩ ∧
        mem 2 = T.var ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, mem 1, hx0, hxl⟩

/-- **Unfolding the outputs.** For a vertex $r$ of a tree with edge lengths, a numbering $\sigma$ of
its vertices and a memory, the memory is a correct output exactly when word $0$ holds $\sigma(v)$
for a vertex $v \ne r$, word $1$ a position $x \in [0, e_v]$ on the edge from the parent $p(v)$ of
$v$ towards $r$ to $v$ such that the point at distance $x$ from $p(v)$ is a global MV, and word $2$
the variance at that point.

Source: derived here. -/
lemma minVarOutputs_iff {r : T.V} {σ : T.V ≃ Fin (Fintype.card T.V)} {mem : ℕ → ℝ} :
    T.MinVarOutputs r σ mem ↔ ∃ v, ∃ hv : v ≠ r, mem 0 = (σ v : ℕ) ∧
      ∃ (hx0 : 0 ≤ mem 1) (hxl : mem 1 ≤ T.len s(T.parentTo r v, v)),
        T.IsGlobalMV ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, mem 1, hx0, hxl⟩ ∧
          mem 2 = T.var ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, mem 1, hx0, hxl⟩ :=
  Iff.rfl

/-- **Some memory is a correct output.** For every vertex $r$ of a tree with positive edge lengths
and a nonempty leaf set, and every numbering $\sigma$ of its vertices, some memory is a correct
output of the MinVar program (`MinVarOutputs`).

Source: derived here. -/
lemma exists_minVarOutputs [Nonempty L] (r : T.V) (σ : T.V ≃ Fin (Fintype.card T.V)) :
    ∃ mem, T.MinVarOutputs r σ mem := by
  obtain ⟨⟨v, hv, hmin⟩, h⟩ := T.minVarRoot_isGlobalMV r
  obtain ⟨hg, hq⟩ := h v hv hmin
  exact ⟨fun a ↦ if a = 0 then ((σ v : ℕ) : ℝ) else if a = 1 then T.optimalPosition r v
    else T.edgeMinVar r v, v, hv, rfl, T.optimalPosition_nonneg hv, T.optimalPosition_le hv, hg,
    hq.symm⟩

/-- **Local minimum-variance roots are balance points.** Let $G$ be an unrooted tree with positive
edge lengths and leaf set $L$ with $n \ge 1$ elements. Every point $p$ of $G$ (a vertex, or a point
at distance $x$ along an edge) defines a rooting of $G$. Write $d_i(p)$ for the path length from
leaf $i$ to $p$, $\operatorname{mean}(p) = \frac{1}{n}\sum_{i \in L} d_i(p)$ and
$\operatorname{var}(p) = \frac{1}{n}\sum_{i \in L} (d_i(p) - \operatorname{mean}(p))^2$. A point
$p_0$ is a local MV if, along every direction at $p_0$, the variance has right derivative $0$ and a
non-negative second right derivative; a global MV minimizes $\operatorname{var}$ over all points;
$p$ is a balance point if, for every edge containing $p$ (its ends included), the leaves on its two
sides have the same mean distance to $p$.

(1) A point is a local MV if and only if it is a balance point.

(2) Every tree has a local MV, and every global MV is a local MV.

(3) If all leaves are at the same distance from a point $r$ (the tree is ultrametric when rooted at
$r$), then $r$ is the unique balance point, the unique local MV and the unique global MV.

(4) For an edge $\{u, v\}$ of length $e_v$, with $|v|$ leaves on the side of $v$,
$S_I(v) = \sum_i d(i, v)$ over those leaves and $S_T(u) = \sum_{i \in L} d(i, u)$, the point $p$ at
distance $x \in [0, e_v]$ from $u$ has

$$\operatorname{var}(p) = (1 - \beta^2)\, x^2 + \Bigl(\alpha - \frac{2 S_T(u) \beta}{n}\Bigr) x +
\operatorname{var}(u),$$

with $\alpha = (2 S_T(u) - 4 (S_I(v) + |v| e_v))/n$ and $\beta = 1 - 2|v|/n$; moreover
$|\beta| < 1$, $S_T(v) = S_T(u) + (n - 2|v|)\, e_v$, and a local MV at distance $x$ with
$0 < x < e_v$ from $u$ lies at the vertex of the parabola.

(5) For every vertex $r$, the MinVar rooting algorithm (Algorithm 1 of the source) rooted at $r$
(its three traversals compute, for each vertex $v \ne r$, the best position $x^*$ on the edge from
the parent $p(v)$ of $v$ towards $r$ to $v$ and the variance $q(x^*)$ there) has a vertex $v \ne r$
with the smallest $q(x^*)$, and for every such $v$ the point at distance $x^*$ from $p(v)$ is a
global MV with variance $q(x^*)$.

Source: [U. Mai, E. Sayyari and S. Mirarab, *Minimum variance rooting of phylogenetic trees and
implications for species tree reconstruction* (Materials and methods: Notations and definitions;
Motivation for MV rooting, Propositions 1 to 3 and the paragraph after them; The MV rooting
algorithm, Proposition 6, Eqs 4 to 7, the paragraph after Eq 6, Algorithm 1 and Theorem
1)][mai2017minimum], stated there for trees in which every internal node of a rooting has at least
two children; the trees here may have vertices of degree two. -/
theorem local_minimum_variance_roots_are_balance_points [Nonempty L] :
    (∀ p, T.IsLocalMV p ↔ T.IsBalanced p) ∧
    ((∃ p, T.IsLocalMV p) ∧ ∀ p, T.IsGlobalMV p → T.IsLocalMV p) ∧
    (∀ r : Point T, (∀ i j, T.leafDist r i = T.leafDist r j) → ∀ p,
      (T.IsBalanced p ↔ T.Same p r) ∧ (T.IsLocalMV p ↔ T.Same p r) ∧
        (T.IsGlobalMV p ↔ T.Same p r)) ∧
    (∀ (u v : T.V) (huv : T.G.Adj u v) (x : ℝ) (hx0 : 0 ≤ x) (hxl : x ≤ T.len s(u, v)),
      T.var ⟨u, v, huv, x, hx0, hxl⟩ =
          (1 - (1 - 2 * (leafSide T u v).card / Fintype.card L) ^ 2) * x ^ 2 +
            ((2 * T.sumAll u - 4 * (T.sumIn u v + (leafSide T u v).card * T.len s(u, v))) /
                Fintype.card L -
              2 * T.sumAll u * (1 - 2 * (leafSide T u v).card / Fintype.card L) /
                Fintype.card L) * x +
            T.varAt u ∧
        |1 - 2 * ((leafSide T u v).card : ℝ) / Fintype.card L| < 1 ∧
        T.sumAll v =
          T.sumAll u + (Fintype.card L - 2 * (leafSide T u v).card) * T.len s(u, v) ∧
        (0 < x → x < T.len s(u, v) → T.IsLocalMV ⟨u, v, huv, x, hx0, hxl⟩ →
            x = -((2 * T.sumAll u - 4 * (T.sumIn u v + (leafSide T u v).card * T.len s(u, v))) /
                  Fintype.card L -
                2 * T.sumAll u * (1 - 2 * (leafSide T u v).card / Fintype.card L) /
                  Fintype.card L) /
              (2 * (1 - (1 - 2 * ((leafSide T u v).card : ℝ) / Fintype.card L) ^ 2)))) ∧
    (∀ r : T.V, (∃ v, v ≠ r ∧ ∀ w, w ≠ r → T.edgeMinVar r v ≤ T.edgeMinVar r w) ∧
      ∀ v (hv : v ≠ r), (∀ w, w ≠ r → T.edgeMinVar r v ≤ T.edgeMinVar r w) →
        T.IsGlobalMV ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, T.optimalPosition r v,
          T.optimalPosition_nonneg hv, T.optimalPosition_le hv⟩ ∧
        T.var ⟨T.parentTo r v, v, (T.adj_parentTo hv).symm, T.optimalPosition r v,
          T.optimalPosition_nonneg hv, T.optimalPosition_le hv⟩ = T.edgeMinVar r v) :=
  ⟨T.isLocalMV_iff_isBalanced, T.exists_isLocalMV_and_isLocalMV_of_isGlobalMV,
    fun _ hr p ↦ ⟨T.isBalanced_iff_same_of_ultrametric hr p,
      (T.isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric hr p).1,
      (T.isLocalMV_iff_and_isGlobalMV_iff_of_ultrametric hr p).2⟩,
    fun _ _ huv _ hx0 hxl ↦
      ⟨T.var_eq_quadratic huv hx0 hxl, T.abs_beta_lt_one huv, T.sumAll_adj huv,
        fun hx0' hxl' h ↦ T.pos_eq_of_isLocalMV huv hx0' hxl' h⟩, T.minVarRoot_isGlobalMV⟩

end MetricTree

end Domains.Biology.Phylogenetics.MinimumVarianceRooting
