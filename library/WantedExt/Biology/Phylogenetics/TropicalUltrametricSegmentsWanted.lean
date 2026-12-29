/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TropicalUltrametricSegments
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability

/-!
# Tree topologies along tropical line segments in ultrametric space

Yoshida and Cox study how the tree topology changes along the tropical line segment
$\Gamma_{u,v}$ between the ultrametrics $u$ and $v$ of two equidistant trees. The ultrametrics,
segments and clades are those of `Domains.Biology.Phylogenetics.TropicalUltrametricSegments`,
where the segment is shown to consist of ultrametrics and to contain its endpoints.

## Main statements

* `tree_topologies_along_tropical_line_segments`: the topology is constant between consecutive
  bending points and on each cell of a tropical polytope spanned by ultrametrics, common clades
  with a common subtree topology persist, one NNI move gives only the two end topologies (with
  possible zero branch lengths), the segment to the star tree runs through the successive
  collapses of the tree, and for $n \ge 5$ random segments miss the star tree.

## Implementation notes

* The first half of item 1 parametrizes $\Gamma_{u,v}$, up to additive constants, by
  $\max(t + u, v)$, $t \in \mathbb R$, with the bending points $t = v_{ij} - u_{ij}$, $i \ne j$.
* The topology of an ultrametric is its set of clades, and a contraction of a topology (zero
  branch lengths) is represented by inclusion of clade sets.
* The source's uniform distribution on equidistant trees of a fixed height is formalized here as
  the normalized $(n-2)$-dimensional Hausdorff measure, for the supremum distance, on their
  ultrametrics with zero diagonal; the source does not specify it.
* The time $O(n^2 \log n)$ of the source's Proposition 6 for computing a segment is not stated,
  and neither is its Proposition 2 (the segment is unique, a geodesic and intrinsic).

## References

* [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (Definitions 2, 3, 4, 7
  and 10, Theorem 3, Proposition 4, Theorems 5, 7, 8 and 9)][yoshidacox2021tropical].
-/

public section

open MeasureTheory

namespace WantedExt.Biology.Phylogenetics.TropicalUltrametricSegmentsWanted

open Domains.Biology.Phylogenetics.TropicalUltrametricSegments

/-- **Tree topologies along tropical line segments in ultrametric space.** Let $X$ be a finite set
of $n$ leaves and $u$, $v$ ultrametrics on $X$: symmetric functions on the pairs of distinct
leaves such that, for all distinct $i, j, k$, the largest of $u_{ij}$, $u_{ik}$, $u_{jk}$ is
attained at least twice. The tropical line segment $\Gamma_{u,v}$ is the set of the coordinatewise
maxima $\max(a_1 + u, a_2 + v)$, $a_1, a_2 \in \mathbb R$, and the topology of an ultrametric $w$
is its set of clades, the leaf sets $C$ with $w_{ij} < w_{ik}$ for all distinct $i, j \in C$ and
$k \notin C$; the clades of the restriction to a leaf set $X_0$ are defined in the same way with
$C \subseteq X_0$ and $k \in X_0 \setminus C$. This definition counts the empty set and every
single leaf as clades, and the source's description of a clade as the set of all descendant leaves
of an internal vertex applies to the clades with at least two leaves. Then:

1. (Topology along a segment.) For reals $s$ and $t$ such that no difference $v_{ij} - u_{ij}$,
   $i \ne j$, lies between them (inclusive), the points $\max(s + u, v)$ and $\max(t + u, v)$ of
   $\Gamma_{u,v}$ have the same clades. More generally, let $(U_l)_{l \in \iota}$ be a finite
   family of ultrametrics, and let $x$ and $y$ be points of the tropical polytope
   $\operatorname{tconv}(U)$ they span (for some reals $a_l$, $x_{ij} = \max_l (a_l + (U_l)_{ij})$
   on the pairs of distinct leaves) with the same type: for every pair of distinct leaves
   $(i, j)$, the indices $l$ for which $(U_l)_{ij} - x_{ij}$ is the largest of the values
   $(U_l)_{i'j'} - x_{i'j'}$, $i' \ne j'$, are the indices for which the same holds for $y$. Then
   $x$ and $y$ are ultrametrics and have the same clades.
2. (Clades are preserved.) If a leaf set $X_0$ is a clade of $u$ and of $v$, and the restrictions
   of $u$ and $v$ to $X_0$ have the same clades, then for every $w \in \Gamma_{u,v}$, $X_0$ is a
   clade of $w$ and the restriction of $w$ to $X_0$ has the same clades as that of $u$.
3. (One NNI apart.) Suppose there are pairwise disjoint nonempty leaf sets $A$, $B$, $C$ such that
   $A$, $B$, $C$ and $A \cup B \cup C$ are clades of both $u$ and $v$, $A \cup B$ is a clade of $u$,
   $A \cup C$ is a clade of $v$, and $u$ and $v$ have the same clades other than $A \cup B$ and
   $A \cup C$: their topologies differ by one nearest neighbour interchange. Then every
   $w \in \Gamma_{u,v}$ has all its clades among those of $u$ or all among those of $v$: it has the
   topology of $u$ or of $v$, possibly with zero branch lengths.
4. (Segments to the star tree.) If $X$ has at least two leaves, then for every point $w$ of
   $\Gamma_{u,0}$, the segment from $u$ to the star tree $0$, there are values $s \le s'$ of $u$
   with no value of $u$ strictly between them, $\theta \in [0, 1]$ and $c \in \mathbb R$ with
   $w = c + (1 - \theta)\max(s, u) + \theta \max(s', u)$ on the pairs of distinct leaves; and
   every such $w$ agrees on the pairs of distinct leaves with a point of $\Gamma_{u,0}$. Here
   $\max(s, u)$ is the ultrametric of the tree obtained from $u$ by collapsing all its speciation
   events below the height $s/2$, that is, $\Gamma_{u,0}$ is the concatenation of the ordinary
   segments between the successive collapses of $u$.
5. (Random segments miss the star tree.) Let $n \ge 5$ and $h > 0$, and let $x$ and $y$ be drawn
   independently from the uniform distribution on the equidistant trees of height $h$: the
   normalized $(n-2)$-dimensional Hausdorff measure, for the supremum distance, on the ultrametrics
   with zero diagonal, nonnegative entries and largest entry $2h$. Then with probability $0$ the
   segment $\Gamma_{x,y}$ contains a point that is constant on the pairs of distinct leaves.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.1,
Definition 2; §2.2, Definitions 3 and 4 and Theorem 3; §3, Proposition 4 and Theorem 5; §4,
Definitions 7 and 10 and Theorems 7, 8 and 9)][yoshidacox2021tropical]. Proposition 4 is stated
there for two points on one straight line of $\Gamma_{u,v}$, and the first half of item 1 is
stated here for two points between consecutive bending points; the second half is the source's
Theorem 3, which it credits to Page, Yoshida and Zhang, with the type of its Definition 4. The
source does not specify the uniform distribution of Theorem 5. -/
public theorem_wanted tree_topologies_along_tropical_line_segments :
    -- 1. the topology is constant between consecutive bending points
    (∀ {X : Type} [Fintype X] [DecidableEq X] (u v : X → X → ℝ),
      IsTropicalUltrametric u → IsTropicalUltrametric v → ∀ s t : ℝ,
        (∀ i j, i ≠ j → v i j - u i j ∉ Set.uIcc s t) → ∀ C : Finset X,
          (IsClade (fun i j => max (s + u i j) (v i j)) C ↔
            IsClade (fun i j => max (t + u i j) (v i j)) C)) ∧
    -- 1. more generally, points in one cell of a tropical polytope spanned by ultrametrics
    (∀ {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] (U : ι → X → X → ℝ),
      (∀ l, IsTropicalUltrametric (U l)) → ∀ x y : X → X → ℝ,
        x ∈ tropicalPolytope U → y ∈ tropicalPolytope U →
          (∀ i j, i ≠ j → tropicalType U x i j = tropicalType U y i j) →
            IsTropicalUltrametric x ∧ IsTropicalUltrametric y ∧
              ∀ C : Finset X, IsClade x C ↔ IsClade y C) ∧
    -- 2. clades with a common subtree topology are preserved
    (∀ {X : Type} [Fintype X] [DecidableEq X] (u v : X → X → ℝ) (X₀ : Finset X),
      IsTropicalUltrametric u → IsTropicalUltrametric v → IsClade u X₀ → IsClade v X₀ →
        (∀ C, IsCladeOn X₀ C u ↔ IsCladeOn X₀ C v) → ∀ w ∈ tropicalSegment u v,
          IsClade w X₀ ∧ ∀ C, IsCladeOn X₀ C w ↔ IsCladeOn X₀ C u) ∧
    -- 3. one nearest neighbour interchange apart
    (∀ {X : Type} [Fintype X] [DecidableEq X] (u v : X → X → ℝ) (A B C : Finset X),
      IsTropicalUltrametric u → IsTropicalUltrametric v →
        A.Nonempty → B.Nonempty → C.Nonempty → Disjoint A B → Disjoint A C → Disjoint B C →
        (∀ D ∈ [A, B, C, A ∪ B ∪ C], IsClade u D ∧ IsClade v D) →
        IsClade u (A ∪ B) → IsClade v (A ∪ C) →
        (∀ D, D ≠ A ∪ B → D ≠ A ∪ C → (IsClade u D ↔ IsClade v D)) →
        ∀ w ∈ tropicalSegment u v,
          (∀ D, IsClade w D → IsClade u D) ∨ ∀ D, IsClade w D → IsClade v D) ∧
    -- 4. the segment to the star tree runs through the successive collapses
    (∀ {X : Type} [Fintype X] [DecidableEq X] (u : X → X → ℝ), IsTropicalUltrametric u →
      let OnSegments : (X → X → ℝ) → Prop := fun w =>
        ∃ (c s s' θ : ℝ), (∃ i j, i ≠ j ∧ u i j = s) ∧ (∃ i j, i ≠ j ∧ u i j = s') ∧ s ≤ s' ∧
          (∀ i j, i ≠ j → ¬(s < u i j ∧ u i j < s')) ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
          ∀ i j, i ≠ j → w i j = c + ((1 - θ) * max s (u i j) + θ * max s' (u i j))
      (∀ w ∈ tropicalSegment u 0, (∃ i j : X, i ≠ j) → OnSegments w) ∧
        ∀ w, OnSegments w → ∃ w' ∈ tropicalSegment u 0, ∀ i j, i ≠ j → w' i j = w i j) ∧
    -- 5. for n ≥ 5, random segments miss the star tree
    (∀ {X : Type} [Fintype X] [DecidableEq X] (h : ℝ), 5 ≤ Fintype.card X → 0 < h →
      let E : Set (X → X → ℝ) := {x | IsTropicalUltrametric x ∧ (∀ i, x i i = 0) ∧
        (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i j ≤ 2 * h) ∧ ∃ i j, x i j = 2 * h}
      let μ : Measure (X → X → ℝ) :=
        ProbabilityTheory.cond (μH[(Fintype.card X : ℝ) - 2]) E
      (μ.prod μ) {p | ∃ w ∈ tropicalSegment p.1 p.2, ∃ c, ∀ i j, i ≠ j → w i j = c} = 0)

end WantedExt.Biology.Phylogenetics.TropicalUltrametricSegmentsWanted
