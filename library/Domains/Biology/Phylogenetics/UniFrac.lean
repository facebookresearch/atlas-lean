/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Probability.FiniteTransport
import MathlibExt.Probability.FiniteTransportCostSum
public import MathlibExt.MeasureTheory.OptimalTransport.Kantorovich
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Probability.WeightLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# UniFrac distances

The UniFrac distances compare two microbial communities (samples) through a phylogeny of their
taxa. Each is a sum over the branches of the phylogeny of a term built from the descendant
proportions of the branch, the shares of the abundance of each sample that descend from it.

A phylogeny is a finite digraph `T` whose arcs (branches) point away from the root; results that
need the tree structure assume `T.IsRootedTree r`. Its leaves `T.leaves`, the vertices with no
outgoing arc, carry the taxa, and a vertex lies below an arc `(u, v)` when it is reachable from
`v`, `v` included. Abundance vectors are functions `V → ℝ≥0`, of which only the leaf values
enter, and branch lengths are a function `l : V × V → ℝ`, of which only the values on arcs enter.

## Main definitions

* `descendantProportion T a e`: the descendant proportion `p_a(e)` of the branch `e` in the
  sample `a`.
* `unweightedUniFrac`, `weightedUniFrac`, `normalizedWeightedUniFrac`, `generalizedUniFrac`: the
  unweighted, raw weighted, normalized weighted and generalized UniFrac distances.
* `unweightedUniFracShare`, `weightedUniFracShare`, `generalizedUniFracShare`: the share of a
  branch in each distance.
* `patristicDistance T l x y`: the total length of the arcs above exactly one of `x` and `y`.

## Main results

* `descendantProportion_of_mem_leaves`, `descendantProportion_eq_sum_children`: the descendant
  proportion of a leaf branch is the abundance of its leaf divided by the total leaf abundance of
  the sample, and on a rooted tree that of any other branch is the sum of those of its child
  branches.
* `unweightedUniFrac_congr`: unweighted UniFrac depends only on which leaves carry abundance.
* `unweightedUniFrac_mem_Icc`: for nonnegative branch lengths, unweighted UniFrac lies in
  `[0, 1]`.
* `generalizedUniFrac_one`: generalized UniFrac with `α = 1` is normalized weighted UniFrac.
* `sum_unweightedUniFracShare`, `sum_weightedUniFracShare`, `sum_generalizedUniFracShare`: the
  branch shares of a nonzero distance add up to `1`.
* `patristicDistance_of_adj`, `patristicDistance_add_of_reach`: on a rooted tree, the two ends of
  an arc are at distance its length, and distances add along directed paths.
* `earthmover_patristicDistance_eq_weightedUniFrac`: on a rooted tree with nonnegative branch
  lengths, raw weighted UniFrac is the earth mover's distance (`FiniteTransport.earthmover`)
  between the normalized leaf abundances of the two samples, with the patristic distance as
  cost.
* `isLeast_primalValues_patristicDistance`: the same for couplings of probability measures
  (`KantorovichWanted.IsCoupling`): raw weighted UniFrac is the least transport cost, and a
  coupling attains it.

## Implementation notes

The definitions accept any finite digraph, any real branch lengths and any real parameter `α`,
and read a division by zero as zero; generalized UniFrac omits from both of its sums the branches
with `p_a(e) + p_b(e) = 0`. The source works with rooted trees and forests, abundance counts that
are natural numbers and `α ∈ [0, 1]`, and gives no convention for vanishing denominators.

The earth mover identity is derived here. The cost of a coupling for the patristic distance is the
sum over the arcs of the length of the arc times the mass the coupling moves across it, and that
mass is at least the difference of the masses of the two distributions below the arc. Equality
is attained because the vertex sets below the arcs form a laminar family: moving mass from a
vertex charged by the first distribution to a vertex charged by the second, inside a smallest
member of the family (or the whole vertex set) that both distributions charge, moves mass across
each arc in the direction of its excess only, and recursion on the number of charged vertices
gives a coupling that moves across each arc exactly the difference of the masses below it.

## References

* [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
  characterization of phylogenetic distances*][fukuyama2019emphasis]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.UniFrac

open scoped BigOperators NNReal
open MathlibExt.Probability.FiniteTransport

variable {V : Type*} [Fintype V]

section Definitions

open Classical in
/-- **Descendant proportion of a branch.** Let $T$ be a finite directed graph on a vertex set $V$,
read as a phylogeny whose arcs (branches) point away from the root. Its leaves are the vertices
with no outgoing arc, and a vertex $x$ lies below a pair $e = (u, v)$ of vertices, in use an arc
$u \to v$, when $x$ is reachable from $v$ by a directed walk ($v$ included). For the abundance
vector $a : V \to [0, \infty)$ of a sample, of which only the values at the leaves are used, the
descendant proportion of $e$ is

$$p_a(e) = \frac{\sum_{x \text{ a leaf below } e} a(x)}{\sum_{x \text{ a leaf}} a(x)},$$

the share of the abundance of the sample that descends from $e$, read as $0$ when every leaf has
abundance $0$.

Source: introduced here, for the descendant proportions $p(b, \mathbf x, \mathcal T)$ of
[J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new characterization
of phylogenetic distances* (Methods, "Branch contributions", Eq. (16))][fukuyama2019emphasis],
which are defined there for the edges $b$ of a rooted forest $\mathcal T$ and a vector $\mathbf x$
of natural-number abundances at its leaves, as the edge abundance of Definition 2 (Eqs. (8)–(9)),
defined there recursively, divided by the total abundance of the leaves. -/
noncomputable def descendantProportion (T : Digraph V) [DecidableRel T.Adj] (a : V → ℝ≥0)
    (e : V × V) : ℝ :=
  (∑ x ∈ T.leaves.filter (Relation.ReflTransGen T.Adj e.2), (a x : ℝ)) /
    ∑ x ∈ T.leaves, (a x : ℝ)

/-- **Unweighted UniFrac distance.** Let $T$ be a finite directed graph on a vertex set $V$, read
as a phylogeny whose arcs (branches) point away from the root, with real arc lengths $l_e$, and let
$a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only the values at the
leaves (the vertices with no outgoing arc) are used. For an arc $e = (u, v)$ let $p_a(e)$ be the
total abundance in $a$ of the leaves reachable from $v$ by a directed walk ($v$ included) divided
by the total leaf abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and
define $p_b(e)$ in the same way. The unweighted UniFrac distance between the samples is

$$d_u(a, b) = \frac{\sum_e l_e \, \bigl|\mathbf 1(p_a(e) > 0) - \mathbf 1(p_b(e) > 0)\bigr|}{\sum_e
l_e},$$

where both sums run over the arcs $e$ of $T$, $\mathbf 1(P)$ is $1$ when $P$ holds and $0$
otherwise, and the quotient is read as $0$ when $\sum_e l_e = 0$.

Source: introduced here, for the unweighted UniFrac distance of [J. Fukuyama, *Emphasis on the
deep or shallow parts of the tree provides a new characterization of phylogenetic distances*
(Background, "Unweighted Unifrac", Eq. (1); Methods, "Branch contributions",
Eq. (17))][fukuyama2019emphasis], which is defined there for rooted trees and forests with branch
lengths and leaf abundance vectors of natural numbers. -/
noncomputable def unweightedUniFrac (T : Digraph V) [DecidableRel T.Adj] (l : V × V → ℝ)
    (a b : V → ℝ≥0) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      l e * |(if 0 < descendantProportion T a e then (1 : ℝ) else 0) -
        (if 0 < descendantProportion T b e then (1 : ℝ) else 0)|) /
    ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2), l e

/-- **Raw weighted UniFrac distance.** Let $T$ be a finite directed graph on a vertex set $V$, read
as a phylogeny whose arcs (branches) point away from the root, with real arc lengths $l_e$, and let
$a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only the values at the
leaves (the vertices with no outgoing arc) are used. For an arc $e = (u, v)$ let $p_a(e)$ be the
total abundance in $a$ of the leaves reachable from $v$ by a directed walk ($v$ included) divided
by the total leaf abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and
define $p_b(e)$ in the same way. The raw weighted UniFrac distance between the samples is

$$d_w(a, b) = \sum_e l_e \, |p_a(e) - p_b(e)|,$$

the sum over the arcs $e$ of $T$.

Source: introduced here, for the raw weighted UniFrac distance of [J. Fukuyama, *Emphasis on the
deep or shallow parts of the tree provides a new characterization of phylogenetic distances*
(Background, "Weighted Unifrac", Eq. (2); Methods, "Branch contributions",
Eq. (19))][fukuyama2019emphasis], which is defined there for rooted trees and forests with branch
lengths and leaf abundance vectors of natural numbers. -/
noncomputable def weightedUniFrac (T : Digraph V) [DecidableRel T.Adj] (l : V × V → ℝ)
    (a b : V → ℝ≥0) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
    l e * |descendantProportion T a e - descendantProportion T b e|

/-- **Normalized weighted UniFrac distance.** Let $T$ be a finite directed graph on a vertex set
$V$, read as a phylogeny whose arcs (branches) point away from the root, with real arc lengths
$l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only
the values at the leaves (the vertices with no outgoing arc) are used. For an arc $e = (u, v)$ let
$p_a(e)$ be the total abundance in $a$ of the leaves reachable from $v$ by a directed walk ($v$
included) divided by the total leaf abundance of $a$, read as $0$ when every leaf has abundance
$0$ in $a$, and define $p_b(e)$ in the same way. The normalized weighted UniFrac distance between
the samples is

$$d_{wn}(a, b) = \frac{\sum_e l_e \, |p_a(e) - p_b(e)|}{\sum_e l_e \, (p_a(e) + p_b(e))},$$

where both sums run over the arcs $e$ of $T$ and the quotient is read as $0$ when its denominator
is $0$.

Source: introduced here, for the normalized weighted UniFrac distance of [J. Fukuyama, *Emphasis
on the deep or shallow parts of the tree provides a new characterization of phylogenetic
distances* (Background, "Weighted Unifrac", Eq. (3))][fukuyama2019emphasis], which is defined
there for rooted trees with branch lengths and leaf abundance vectors of natural numbers. -/
noncomputable def normalizedWeightedUniFrac (T : Digraph V) [DecidableRel T.Adj]
    (l : V × V → ℝ) (a b : V → ℝ≥0) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      l e * |descendantProportion T a e - descendantProportion T b e|) /
    ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      l e * (descendantProportion T a e + descendantProportion T b e)

/-- **Generalized UniFrac distance.** Let $T$ be a finite directed graph on a vertex set $V$, read
as a phylogeny whose arcs (branches) point away from the root, with real arc lengths $l_e$, and let
$a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only the values at the
leaves (the vertices with no outgoing arc) are used. For an arc $e = (u, v)$ let $p_a(e)$ be the
total abundance in $a$ of the leaves reachable from $v$ by a directed walk ($v$ included) divided
by the total leaf abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and
define $p_b(e)$ in the same way. For a real parameter $\alpha$, the generalized UniFrac distance
between the samples is

$$d_g(a, b, \alpha) = \frac{\sum_e l_e \, (p_a(e) + p_b(e))^{\alpha} \left|\dfrac{p_a(e) -
p_b(e)}{p_a(e) + p_b(e)}\right|}{\sum_e l_e \, (p_a(e) + p_b(e))^{\alpha}},$$

where both sums run over the arcs $e$ of $T$ with $p_a(e) + p_b(e) \neq 0$, the arcs with
$p_a(e) + p_b(e) = 0$ being omitted, $s^{\alpha}$ is the real power of the positive number $s$,
and the quotient is read as $0$ when its denominator is $0$.

Source: introduced here, for the generalized UniFrac distance of [J. Fukuyama, *Emphasis on the
deep or shallow parts of the tree provides a new characterization of phylogenetic distances*
(Background, "Generalized Unifrac", Eq. (4))][fukuyama2019emphasis], which is defined there for
$\alpha \in [0, 1]$ on rooted trees with branch lengths and leaf abundance vectors of natural
numbers; the source gives no convention for the branches with $p_a(e) + p_b(e) = 0$. -/
noncomputable def generalizedUniFrac (T : Digraph V) [DecidableRel T.Adj] (l : V × V → ℝ)
    (α : ℝ) (a b : V → ℝ≥0) : ℝ :=
  (∑ e ∈ (Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2)).filter
        (fun e => descendantProportion T a e + descendantProportion T b e ≠ 0),
      l e * (descendantProportion T a e + descendantProportion T b e) ^ α *
        |(descendantProportion T a e - descendantProportion T b e) /
          (descendantProportion T a e + descendantProportion T b e)|) /
    ∑ e ∈ (Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2)).filter
        (fun e => descendantProportion T a e + descendantProportion T b e ≠ 0),
      l e * (descendantProportion T a e + descendantProportion T b e) ^ α

/-- **Share of a branch in unweighted UniFrac.** Let $T$ be a finite directed graph on a vertex set
$V$, read as a phylogeny whose arcs (branches) point away from the root, with real arc lengths
$l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only the
values at the leaves (the vertices with no outgoing arc) are used. For a pair $e = (u, v)$ of
vertices, in use an arc, let $p_a(e)$ be the total abundance in $a$ of the leaves reachable from $v$
by a directed walk ($v$ included) divided by the total leaf abundance of $a$, read as $0$ when every
leaf has abundance $0$ in $a$, and define $p_b(e)$ in the same way. With $L = \sum_f l_f$ and
$d_u(a, b) = \sum_f l_f \, |\mathbf 1(p_a(f) > 0) - \mathbf 1(p_b(f) > 0)| / L$ the unweighted
UniFrac distance, both sums over the arcs $f$ of $T$, $\mathbf 1(P)$ equal to $1$ when $P$ holds and
$0$ otherwise, and $d_u(a, b)$ read as $0$ when $L = 0$, the share of $e$ in $d_u(a, b)$ is

$$\frac{l_e \, \bigl|\mathbf 1(p_a(e) > 0) - \mathbf 1(p_b(e) > 0)\bigr|}{d_u(a, b) \, L},$$

read as $0$ when $d_u(a, b) \, L = 0$.

Source: introduced here, for the proportion $\mathrm{ufcont}$ of the unweighted UniFrac distance
contributed by a branch in [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree
provides a new characterization of phylogenetic distances* (Methods, "Branch contributions",
Eq. (18))][fukuyama2019emphasis], which is defined there for rooted trees and forests with branch
lengths and leaf abundance vectors of natural numbers. -/
noncomputable def unweightedUniFracShare (T : Digraph V) [DecidableRel T.Adj]
    (l : V × V → ℝ) (a b : V → ℝ≥0) (e : V × V) : ℝ :=
  l e * |(if 0 < descendantProportion T a e then (1 : ℝ) else 0) -
      (if 0 < descendantProportion T b e then (1 : ℝ) else 0)| /
    (unweightedUniFrac T l a b * ∑ f ∈ Finset.univ.filter (fun f : V × V => T.Adj f.1 f.2), l f)

/-- **Share of a branch in raw weighted UniFrac.** Let $T$ be a finite directed graph on a vertex
set $V$, read as a phylogeny whose arcs (branches) point away from the root, with real arc lengths
$l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only
the values at the leaves (the vertices with no outgoing arc) are used. For a pair $e = (u, v)$ of
vertices, in use an arc, let $p_a(e)$ be the total abundance in $a$ of the leaves reachable from
$v$ by a directed walk ($v$ included) divided by the total leaf abundance of $a$, read as $0$ when
every leaf has abundance $0$ in $a$, and define $p_b(e)$ in the same way. With
$d_w(a, b) = \sum_f l_f \, |p_a(f) - p_b(f)|$ the raw weighted UniFrac distance, the sum over the
arcs $f$ of $T$, the share of $e$ in $d_w(a, b)$ is

$$\frac{l_e \, |p_a(e) - p_b(e)|}{d_w(a, b)},$$

read as $0$ when $d_w(a, b) = 0$.

Source: introduced here, for the proportion $\mathrm{wufcont}$ of the raw weighted UniFrac
distance contributed by a branch in [J. Fukuyama, *Emphasis on the deep or shallow parts of the
tree provides a new characterization of phylogenetic distances* (Methods, "Branch contributions",
Eq. (20))][fukuyama2019emphasis], which is defined there for rooted trees and forests with branch
lengths and leaf abundance vectors of natural numbers. -/
noncomputable def weightedUniFracShare (T : Digraph V) [DecidableRel T.Adj]
    (l : V × V → ℝ) (a b : V → ℝ≥0) (e : V × V) : ℝ :=
  l e * |descendantProportion T a e - descendantProportion T b e| / weightedUniFrac T l a b

/-- **Share of a branch in generalized UniFrac.** Let $T$ be a finite directed graph on a vertex
set $V$, read as a phylogeny whose arcs (branches) point away from the root, with real arc lengths
$l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples, of which only
the values at the leaves (the vertices with no outgoing arc) are used. For a pair $e = (u, v)$ of
vertices, in use an arc, let $p_a(e)$ be the total abundance in $a$ of the leaves reachable from
$v$ by a directed walk ($v$ included) divided by the total leaf abundance of $a$, read as $0$ when
every leaf has abundance $0$ in $a$, and define $p_b(e)$ in the same way. For a real parameter
$\alpha$ put

$$t_e = l_e \, (p_a(e) + p_b(e))^{\alpha} \left|\frac{p_a(e) - p_b(e)}{p_a(e) +
p_b(e)}\right|,$$

with $s^{\alpha}$ the real power of $s$ and divisions by $0$ read as $0$, so that $t_e = 0$ when
$p_a(e) + p_b(e) = 0$. The share of $e$ in the generalized UniFrac distance is

$$\frac{t_e}{\sum_f t_f},$$

where the sum runs over the arcs $f$ of $T$ with $p_a(f) + p_b(f) \neq 0$, read as $0$ when that
sum is $0$.

Source: introduced here, for the proportion $\mathrm{gufcont}$ of the generalized UniFrac distance
contributed by a branch in [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree
provides a new characterization of phylogenetic distances* (Methods, "Branch contributions",
Eqs. (21)–(22))][fukuyama2019emphasis], which is defined there for rooted trees and forests with
branch lengths and leaf abundance vectors of natural numbers, as the term of the branch divided by
the sum of the terms over all branches, the form in which Eq. (21) writes the generalized UniFrac
distance, without the denominator of Eq. (4). -/
noncomputable def generalizedUniFracShare (T : Digraph V) [DecidableRel T.Adj]
    (l : V × V → ℝ) (α : ℝ) (a b : V → ℝ≥0) (e : V × V) : ℝ :=
  l e * (descendantProportion T a e + descendantProportion T b e) ^ α *
      |(descendantProportion T a e - descendantProportion T b e) /
        (descendantProportion T a e + descendantProportion T b e)| /
    ∑ f ∈ (Finset.univ.filter (fun f : V × V => T.Adj f.1 f.2)).filter
        (fun f => descendantProportion T a f + descendantProportion T b f ≠ 0),
      l f * (descendantProportion T a f + descendantProportion T b f) ^ α *
        |(descendantProportion T a f - descendantProportion T b f) /
          (descendantProportion T a f + descendantProportion T b f)|

open Classical in
/-- **Patristic distance in a phylogeny.** Let $T$ be a finite directed graph on a vertex set $V$,
read as a phylogeny whose arcs (branches) point away from the root, with real arc lengths $l_e$,
and say that a vertex $x$ lies below an arc $e = (u, v)$ when $x$ is reachable from $v$ by a
directed walk ($v$ included). The patristic distance between vertices $x$ and $y$ is the total
length of the arcs below which exactly one of $x$ and $y$ lies,

$$d_T(x, y) = \sum_e l_e \, \bigl|\mathbf 1(x \text{ lies below } e) - \mathbf 1(y \text{ lies
below } e)\bigr|,$$

where the sum runs over the arcs $e$ of $T$ and $\mathbf 1(P)$ is $1$ when $P$ holds and $0$
otherwise.

Source: introduced here, for the cost of moving earth along the tree in the earth mover's
description of weighted UniFrac in [J. Fukuyama, *Emphasis on the deep or shallow parts of the
tree provides a new characterization of phylogenetic distances* (Background, "Weighted Unifrac",
the paragraph after Eq. (3))][fukuyama2019emphasis], which speaks there only of the work needed to
move one pile of earth onto the other. -/
noncomputable def patristicDistance (T : Digraph V) [DecidableRel T.Adj] (l : V × V → ℝ)
    (x y : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
    l e * |(if Relation.ReflTransGen T.Adj e.2 x then (1 : ℝ) else 0) -
      (if Relation.ReflTransGen T.Adj e.2 y then (1 : ℝ) else 0)|

end Definitions

section Basic

variable (T : Digraph V) [DecidableRel T.Adj]

theorem descendantProportion_nonneg (a : V → ℝ≥0) (e : V × V) :
    0 ≤ descendantProportion T a e :=
  div_nonneg (Finset.sum_nonneg fun x _ => NNReal.coe_nonneg (a x))
    (Finset.sum_nonneg fun x _ => NNReal.coe_nonneg (a x))

open Classical in
theorem descendantProportion_pos_iff (a : V → ℝ≥0) (e : V × V) :
    0 < descendantProportion T a e ↔
      ∃ x ∈ T.leaves, Relation.ReflTransGen T.Adj e.2 x ∧ a x ≠ 0 := by
  unfold descendantProportion
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hzero : ∑ x ∈ T.leaves.filter (Relation.ReflTransGen T.Adj e.2), (a x : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.mem_filter] at hx
        simp [hne x hx.1 hx.2]
    rw [hzero, zero_div] at h
    exact lt_irrefl 0 h
  · rintro ⟨x, hx, hxe, hax⟩
    have hpos : (0 : ℝ) < a x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hax)
    have hnum : (a x : ℝ) ≤ ∑ y ∈ T.leaves.filter (Relation.ReflTransGen T.Adj e.2), (a y : ℝ) :=
      Finset.single_le_sum (fun y _ => NNReal.coe_nonneg (a y)) (Finset.mem_filter.2 ⟨hx, hxe⟩)
    have hden : ∑ y ∈ T.leaves.filter (Relation.ReflTransGen T.Adj e.2), (a y : ℝ) ≤
        ∑ y ∈ T.leaves, (a y : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun y _ _ => NNReal.coe_nonneg (a y))
    exact div_pos (by linarith) (by linarith)

theorem unweightedUniFrac_comm (l : V × V → ℝ) (a b : V → ℝ≥0) :
    unweightedUniFrac T l a b = unweightedUniFrac T l b a := by
  unfold unweightedUniFrac
  simp only [abs_sub_comm]

@[simp]
theorem unweightedUniFrac_self (l : V × V → ℝ) (a : V → ℝ≥0) :
    unweightedUniFrac T l a a = 0 := by
  simp [unweightedUniFrac]

theorem weightedUniFrac_comm (l : V × V → ℝ) (a b : V → ℝ≥0) :
    weightedUniFrac T l a b = weightedUniFrac T l b a := by
  unfold weightedUniFrac
  simp only [abs_sub_comm]

@[simp]
theorem weightedUniFrac_self (l : V × V → ℝ) (a : V → ℝ≥0) :
    weightedUniFrac T l a a = 0 := by
  simp [weightedUniFrac]

theorem normalizedWeightedUniFrac_comm (l : V × V → ℝ) (a b : V → ℝ≥0) :
    normalizedWeightedUniFrac T l a b = normalizedWeightedUniFrac T l b a := by
  unfold normalizedWeightedUniFrac
  simp only [abs_sub_comm, add_comm (descendantProportion T a _)]

@[simp]
theorem normalizedWeightedUniFrac_self (l : V × V → ℝ) (a : V → ℝ≥0) :
    normalizedWeightedUniFrac T l a a = 0 := by
  simp [normalizedWeightedUniFrac]

theorem generalizedUniFrac_comm (l : V × V → ℝ) (α : ℝ) (a b : V → ℝ≥0) :
    generalizedUniFrac T l α a b = generalizedUniFrac T l α b a := by
  unfold generalizedUniFrac
  simp only [add_comm (descendantProportion T a _), abs_div, abs_sub_comm]

@[simp]
theorem generalizedUniFrac_self (l : V × V → ℝ) (α : ℝ) (a : V → ℝ≥0) :
    generalizedUniFrac T l α a a = 0 := by
  simp [generalizedUniFrac]

theorem unweightedUniFrac_nonneg {l : V × V → ℝ} (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e)
    (a b : V → ℝ≥0) : 0 ≤ unweightedUniFrac T l a b := by
  unfold unweightedUniFrac
  refine div_nonneg (Finset.sum_nonneg fun e he => ?_) (Finset.sum_nonneg fun e he => ?_)
  · exact mul_nonneg (hl e (Finset.mem_filter.1 he).2) (abs_nonneg _)
  · exact hl e (Finset.mem_filter.1 he).2

theorem unweightedUniFrac_le_one {l : V × V → ℝ} (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e)
    (a b : V → ℝ≥0) : unweightedUniFrac T l a b ≤ 1 := by
  unfold unweightedUniFrac
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun e he => ?_)
    (Finset.sum_nonneg fun e he => hl e (Finset.mem_filter.1 he).2)
  have hle : |(if 0 < descendantProportion T a e then (1 : ℝ) else 0) -
      (if 0 < descendantProportion T b e then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  calc l e * |(if 0 < descendantProportion T a e then (1 : ℝ) else 0) -
        (if 0 < descendantProportion T b e then (1 : ℝ) else 0)| ≤ l e * 1 :=
        mul_le_mul_of_nonneg_left hle (hl e (Finset.mem_filter.1 he).2)
    _ = l e := mul_one _

/-- **Unweighted UniFrac lies between $0$ and $1$.** Let $T$ be a finite directed graph on a vertex
set $V$, read as a phylogeny whose arcs (branches) point away from the root, with nonnegative arc
lengths $l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples. For an
arc $e = (u, v)$ let $p_a(e)$ be the total abundance in $a$ of the leaves (the vertices with no
outgoing arc) reachable from $v$ by a directed walk ($v$ included) divided by the total leaf
abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and define $p_b(e)$ in the
same way. Then the unweighted UniFrac distance

$$d_u(a, b) = \frac{\sum_e l_e \, \bigl|\mathbf 1(p_a(e) > 0) - \mathbf 1(p_b(e) > 0)\bigr|}{\sum_e
l_e},$$

with both sums over the arcs $e$ of $T$, $\mathbf 1(P)$ equal to $1$ when $P$ holds and $0$
otherwise, and the quotient read as $0$ when $\sum_e l_e = 0$, satisfies $0 \le d_u(a, b) \le 1$.

Source: derived here. -/
theorem unweightedUniFrac_mem_Icc {l : V × V → ℝ} (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e)
    (a b : V → ℝ≥0) : unweightedUniFrac T l a b ∈ Set.Icc 0 1 :=
  ⟨unweightedUniFrac_nonneg T hl a b, unweightedUniFrac_le_one T hl a b⟩

/-- **Unweighted UniFrac depends only on presence and absence.** Let $T$ be a finite directed graph
on a vertex set $V$, read as a phylogeny whose arcs (branches) point away from the root, with real
arc lengths $l_e$, and let $a, a', b, b' : V \to [0, \infty)$ be abundance vectors such that, at
every leaf (vertex with no outgoing arc), $a$ vanishes exactly when $a'$ does and $b$ vanishes
exactly when $b'$ does. Then $d_u(a, b) = d_u(a', b')$, where $d_u$ is the unweighted UniFrac
distance

$$d_u(a, b) = \frac{\sum_e l_e \, \bigl|\mathbf 1(p_a(e) > 0) - \mathbf 1(p_b(e) > 0)\bigr|}{\sum_e
l_e},$$

with both sums over the arcs $e = (u, v)$ of $T$, $p_a(e)$ the total abundance in $a$ of the leaves
reachable from $v$ by a directed walk ($v$ included) divided by the total leaf abundance of $a$
(read as $0$ when every leaf has abundance $0$ in $a$), $\mathbf 1(P)$ equal to $1$ when $P$ holds
and $0$ otherwise, and the quotient read as $0$ when $\sum_e l_e = 0$.

Source: [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
characterization of phylogenetic distances* (Background, "Unweighted Unifrac", the paragraph
after Eq. (1))][fukuyama2019emphasis], which states it for rooted trees with branch lengths and
leaf abundance vectors of natural numbers. -/
theorem unweightedUniFrac_congr (l : V × V → ℝ) {a a' b b' : V → ℝ≥0}
    (ha : ∀ x ∈ T.leaves, a x ≠ 0 ↔ a' x ≠ 0) (hb : ∀ x ∈ T.leaves, b x ≠ 0 ↔ b' x ≠ 0) :
    unweightedUniFrac T l a b = unweightedUniFrac T l a' b' := by
  have key : ∀ {c c' : V → ℝ≥0}, (∀ x ∈ T.leaves, c x ≠ 0 ↔ c' x ≠ 0) → ∀ e : V × V,
      (0 < descendantProportion T c e ↔ 0 < descendantProportion T c' e) := by
    intro c c' hc e
    rw [descendantProportion_pos_iff, descendantProportion_pos_iff]
    exact ⟨fun ⟨x, hx, hxe, h⟩ => ⟨x, hx, hxe, (hc x hx).1 h⟩,
      fun ⟨x, hx, hxe, h⟩ => ⟨x, hx, hxe, (hc x hx).2 h⟩⟩
  unfold unweightedUniFrac
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_congr (key ha e) rfl rfl, if_congr (key hb e) rfl rfl]

/-- **Generalized UniFrac at $\alpha = 1$ is normalized weighted UniFrac.** Let $T$ be a finite
directed graph on a vertex set $V$, read as a phylogeny whose arcs (branches) point away from the
root, with real arc lengths $l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of
two samples. For an arc $e = (u, v)$ let $p_a(e)$ be the total abundance in $a$ of the leaves (the
vertices with no outgoing arc) reachable from $v$ by a directed walk ($v$ included) divided by the
total leaf abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and define
$p_b(e)$ in the same way. Then

$$\frac{\sum_e l_e \, (p_a(e) + p_b(e)) \left|\dfrac{p_a(e) - p_b(e)}{p_a(e) +
p_b(e)}\right|}{\sum_e l_e \, (p_a(e) + p_b(e))} = \frac{\sum_{e'} l_{e'} \, |p_a(e') -
p_b(e')|}{\sum_{e'} l_{e'} \, (p_a(e') + p_b(e'))},$$

where the sums over $e$ run over the arcs with $p_a(e) + p_b(e) \neq 0$, those over $e'$ over all
arcs, and each quotient is read as $0$ when its denominator is $0$: the generalized UniFrac
distance with $\alpha = 1$ equals the normalized weighted UniFrac distance.

Source: [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
characterization of phylogenetic distances* (Background, "Generalized Unifrac", the paragraph
after Eq. (4))][fukuyama2019emphasis], which states that Eq. (4) with $\alpha = 1$ is weighted
UniFrac, for rooted trees with branch lengths and leaf abundance vectors of natural numbers. -/
theorem generalizedUniFrac_one (l : V × V → ℝ) (a b : V → ℝ≥0) :
    generalizedUniFrac T l 1 a b = normalizedWeightedUniFrac T l a b := by
  unfold generalizedUniFrac normalizedWeightedUniFrac
  have hnum : ∀ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      (if descendantProportion T a e + descendantProportion T b e ≠ 0 then
        l e * (descendantProportion T a e + descendantProportion T b e) ^ (1 : ℝ) *
          |(descendantProportion T a e - descendantProportion T b e) /
            (descendantProportion T a e + descendantProportion T b e)| else 0) =
        l e * |descendantProportion T a e - descendantProportion T b e| := by
    intro e _
    have hpa := descendantProportion_nonneg T a e
    have hpb := descendantProportion_nonneg T b e
    split_ifs with h
    · have hs : 0 < descendantProportion T a e + descendantProportion T b e :=
        lt_of_le_of_ne (by linarith) (Ne.symm h)
      rw [Real.rpow_one, abs_div, abs_of_pos hs]
      field_simp
    · push Not at h
      have h1 : descendantProportion T a e = 0 := by linarith
      have h2 : descendantProportion T b e = 0 := by linarith
      simp [h1, h2]
  have hden : ∀ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      (if descendantProportion T a e + descendantProportion T b e ≠ 0 then
        l e * (descendantProportion T a e + descendantProportion T b e) ^ (1 : ℝ) else 0) =
        l e * (descendantProportion T a e + descendantProportion T b e) := by
    intro e _
    split_ifs with h
    · rw [Real.rpow_one]
    · push Not at h
      rw [h, mul_zero]
  set A := Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2) with hA
  have hnum' : ∑ e ∈ A.filter (fun e => descendantProportion T a e +
      descendantProportion T b e ≠ 0),
      l e * (descendantProportion T a e + descendantProportion T b e) ^ (1 : ℝ) *
        |(descendantProportion T a e - descendantProportion T b e) /
          (descendantProportion T a e + descendantProportion T b e)| =
      ∑ e ∈ A, l e * |descendantProportion T a e - descendantProportion T b e| := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl hnum
  have hden' : ∑ e ∈ A.filter (fun e => descendantProportion T a e +
      descendantProportion T b e ≠ 0),
      l e * (descendantProportion T a e + descendantProportion T b e) ^ (1 : ℝ) =
      ∑ e ∈ A, l e * (descendantProportion T a e + descendantProportion T b e) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl hden
  rw [hnum', hden']

/-- **The branch shares of unweighted UniFrac add up to $1$.** Let $T$ be a finite directed graph
on a vertex set $V$, read as a phylogeny whose arcs (branches) point away from the root, with real
arc lengths $l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples. For
an arc $e = (u, v)$ let $p_a(e)$ be the total abundance in $a$ of the leaves (the vertices with no
outgoing arc) reachable from $v$ by a directed walk ($v$ included) divided by the total leaf
abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and define $p_b(e)$ in the
same way. Let $L = \sum_f l_f$ and let
$d_u(a, b) = \sum_f l_f \, |\mathbf 1(p_a(f) > 0) - \mathbf 1(p_b(f) > 0)| / L$ be the unweighted
UniFrac distance (read as $0$ when $L = 0$), where the sums run over the arcs $f$ of $T$ and
$\mathbf 1(P)$ is $1$ when $P$ holds and $0$ otherwise, and let the share of an arc $e$ be
$l_e \, |\mathbf 1(p_a(e) > 0) - \mathbf 1(p_b(e) > 0)| / (d_u(a, b) \, L)$. If
$d_u(a, b) \neq 0$, the shares of the arcs of $T$ add up to $1$.

Source: derived here. -/
theorem sum_unweightedUniFracShare (l : V × V → ℝ) {a b : V → ℝ≥0}
    (h : unweightedUniFrac T l a b ≠ 0) :
    ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      unweightedUniFracShare T l a b e = 1 := by
  unfold unweightedUniFracShare
  rw [← Finset.sum_div]
  set N := ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      l e * |(if 0 < descendantProportion T a e then (1 : ℝ) else 0) -
        (if 0 < descendantProportion T b e then (1 : ℝ) else 0)| with hN
  set L := ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2), l e with hL
  have hdu : unweightedUniFrac T l a b = N / L := rfl
  rw [hdu] at h ⊢
  have hL0 : L ≠ 0 := fun h0 => h (by rw [h0, div_zero])
  have hN0 : N ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  rw [div_mul_cancel₀ N hL0, div_self hN0]

/-- **The branch shares of raw weighted UniFrac add up to $1$.** Let $T$ be a finite directed
graph on a vertex set $V$, read as a phylogeny whose arcs (branches) point away from the root, with
real arc lengths $l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples.
For an arc $e = (u, v)$ let $p_a(e)$ be the total abundance in $a$ of the leaves (the vertices with
no outgoing arc) reachable from $v$ by a directed walk ($v$ included) divided by the total leaf
abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and define $p_b(e)$ in the
same way. Let $d_w(a, b) = \sum_f l_f \, |p_a(f) - p_b(f)|$ be the raw weighted UniFrac distance,
the sum over the arcs $f$ of $T$, and let the share of an arc $e$ be
$l_e \, |p_a(e) - p_b(e)| / d_w(a, b)$. If $d_w(a, b) \neq 0$, the shares of the arcs of $T$ add up
to $1$.

Source: derived here. -/
theorem sum_weightedUniFracShare (l : V × V → ℝ) {a b : V → ℝ≥0}
    (h : weightedUniFrac T l a b ≠ 0) :
    ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      weightedUniFracShare T l a b e = 1 := by
  unfold weightedUniFracShare
  rw [← Finset.sum_div]
  exact div_self h

/-- **The branch shares of generalized UniFrac add up to $1$.** Let $T$ be a finite directed graph
on a vertex set $V$, read as a phylogeny whose arcs (branches) point away from the root, with real
arc lengths $l_e$, and let $a, b : V \to [0, \infty)$ be the abundance vectors of two samples. For
an arc $e = (u, v)$ let $p_a(e)$ be the total abundance in $a$ of the leaves (the vertices with no
outgoing arc) reachable from $v$ by a directed walk ($v$ included) divided by the total leaf
abundance of $a$, read as $0$ when every leaf has abundance $0$ in $a$, and define $p_b(e)$ in the
same way. For a real parameter $\alpha$ let
$t_e = l_e \, (p_a(e) + p_b(e))^{\alpha} \, |(p_a(e) - p_b(e)) / (p_a(e) + p_b(e))|$, with
$s^{\alpha}$ the real power of $s$ and divisions by $0$ read as $0$; let the share of an arc $e$ be
$t_e / \sum_f t_f$ and let the generalized UniFrac distance be
$d_g(a, b, \alpha) = \sum_f t_f / \sum_f l_f \, (p_a(f) + p_b(f))^{\alpha}$, where the sums run
over the arcs $f$ of $T$ with $p_a(f) + p_b(f) \neq 0$ and each quotient is read as $0$ when its
denominator is $0$. If $d_g(a, b, \alpha) \neq 0$, the shares of the arcs of $T$ add up to $1$.

Source: derived here. -/
theorem sum_generalizedUniFracShare (l : V × V → ℝ) (α : ℝ) {a b : V → ℝ≥0}
    (h : generalizedUniFrac T l α a b ≠ 0) :
    ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      generalizedUniFracShare T l α a b e = 1 := by
  unfold generalizedUniFracShare
  rw [← Finset.sum_div]
  set A := Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2) with hA
  set t : V × V → ℝ := fun e =>
    l e * (descendantProportion T a e + descendantProportion T b e) ^ α *
      |(descendantProportion T a e - descendantProportion T b e) /
        (descendantProportion T a e + descendantProportion T b e)| with ht
  have hfilter : ∑ e ∈ A.filter (fun e => descendantProportion T a e +
      descendantProportion T b e ≠ 0), t e = ∑ e ∈ A, t e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with hs
    · rfl
    · push Not at hs
      simp [ht, hs]
  have hG : ∑ e ∈ A.filter (fun e => descendantProportion T a e +
      descendantProportion T b e ≠ 0), t e ≠ 0 := by
    intro h0
    apply h
    unfold generalizedUniFrac
    rw [← hA]
    exact (congrArg (· / _) h0).trans (zero_div _)
  change (∑ e ∈ A, t e) / (∑ e ∈ A.filter _, t e) = 1
  rw [← hfilter]
  exact div_self hG

end Basic

section Tree

section Reach

variable {W : Type*} {T : Digraph W} {r : W}

-- In a rooted tree, a vertex has at most one parent.
private theorem parent_eq_of_adj (hT : T.IsRootedTree r) {u u' w : W} (hu : T.Adj u w)
    (hu' : T.Adj u' w) : u = u' :=
  (hT.2.2.1 w fun hw => hT.2.1 u (hw ▸ hu)).unique hu hu'

-- In a rooted tree, two ancestors of a common vertex are comparable for reachability: the
-- reversed adjacency, from a vertex to its parent, is right-unique.
private theorem reach_or_reach (hT : T.IsRootedTree r) {x y z : W}
    (hx : Relation.ReflTransGen T.Adj x z) (hy : Relation.ReflTransGen T.Adj y z) :
    Relation.ReflTransGen T.Adj x y ∨ Relation.ReflTransGen T.Adj y x := by
  have hU : Relator.RightUnique (Function.swap T.Adj) := fun _ _ _ h₁ h₂ =>
    parent_eq_of_adj hT h₁ h₂
  rcases Relation.ReflTransGen.total_of_right_unique hU (Relation.reflTransGen_swap.2 hx)
      (Relation.reflTransGen_swap.2 hy) with h | h
  · exact Or.inr (Relation.reflTransGen_swap.1 h)
  · exact Or.inl (Relation.reflTransGen_swap.1 h)

-- In a rooted tree, a child of `v` reaching another child of `v` is that child: the last arc
-- into the second child comes from its only parent `v`, which would close a cycle through `v`.
private theorem eq_of_adj_of_adj_of_reach (hT : T.IsRootedTree r) {v w w' : W}
    (hw : T.Adj v w) (hw' : T.Adj v w') (h : Relation.ReflTransGen T.Adj w w') : w = w' := by
  obtain h | ⟨c, hwc, hcw'⟩ := h.cases_tail
  · exact h.symm
  · obtain rfl := parent_eq_of_adj hT hcw' hw'
    exact absurd (Relation.TransGen.head' hw hwc) (hT.1 c)

end Reach

variable {T : Digraph V} [DecidableRel T.Adj] {r : V}

open Classical in
/-- **The descendant proportion of a leaf branch.** Let $T$ be a finite directed graph on a vertex
set $V$, read as a phylogeny whose arcs (branches) point away from the root, whose leaves are the
vertices with no outgoing arc, and let $a : V \to [0, \infty)$ be the abundance vector of a sample.
For a pair $e = (u, v)$ of vertices with $v$ a leaf, the descendant proportion of $e$, the total
abundance of the leaves reachable from $v$ by a directed walk ($v$ included) divided by the total
leaf abundance, is the abundance of $v$ divided by the total leaf abundance:

$$p_a(e) = \frac{a(v)}{\sum_{x \text{ a leaf}} a(x)},$$

read as $0$ when every leaf has abundance $0$.

Source: [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
characterization of phylogenetic distances* (Methods, Definition 2, Eqs. (8)–(9), and "Branch
contributions", Eq. (16))][fukuyama2019emphasis], which defines, for rooted forests with leaf
abundance vectors of natural numbers, the abundance of a leaf edge as the abundance of its
leaf. -/
theorem descendantProportion_of_mem_leaves (a : V → ℝ≥0) {e : V × V} (he : e.2 ∈ T.leaves) :
    descendantProportion T a e = a e.2 / ∑ x ∈ T.leaves, (a x : ℝ) := by
  unfold descendantProportion
  have hset : T.leaves.filter (Relation.ReflTransGen T.Adj e.2) = {e.2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => (Relation.reflTransGen_iff_eq (Digraph.mem_leaves.1 he)).1 h.2, ?_⟩
    rintro rfl
    exact ⟨he, .refl⟩
  rw [hset, Finset.sum_singleton]

open Classical in
/-- **Descendant proportions add up over child branches.** Let $T$ be a finite rooted tree on a
vertex set $V$ with root $r$: a directed graph without directed cycles in which $r$ has no parent,
every other vertex has exactly one parent, and every vertex is reachable from $r$. Its leaves are
the vertices with no outgoing arc. Let $a : V \to [0, \infty)$ be the abundance vector of a sample,
and for a pair $e = (u, v)$ of vertices let $p_a(e)$ be the total abundance of the leaves reachable
from $v$ by a directed walk ($v$ included) divided by the total leaf abundance, read as $0$ when
every leaf has abundance $0$. If $v$ is not a leaf, then

$$p_a(e) = \sum_{w \,:\, v \to w} p_a(v, w),$$

the sum over the vertices $w$ with an arc $v \to w$.

Source: [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
characterization of phylogenetic distances* (Methods, Definition 2, Eqs. (8)–(9), and "Branch
contributions", Eq. (16))][fukuyama2019emphasis], which defines, for rooted forests with leaf
abundance vectors of natural numbers, the abundance of an edge that is not a leaf edge as the sum
of the abundances of its child edges. -/
theorem descendantProportion_eq_sum_children (hT : T.IsRootedTree r) (a : V → ℝ≥0)
    {e : V × V} (he : e.2 ∉ T.leaves) :
    descendantProportion T a e =
      ∑ w ∈ Finset.univ.filter (T.Adj e.2), descendantProportion T a (e.2, w) := by
  unfold descendantProportion
  rw [← Finset.sum_div]
  congr 1
  have hdisj : ((Finset.univ.filter (T.Adj e.2) : Finset V) : Set V).PairwiseDisjoint
      fun w => T.leaves.filter (Relation.ReflTransGen T.Adj w) := by
    intro w hw w' hw' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    replace hw := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    replace hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw')).2
    obtain hww' | hw'w := reach_or_reach hT (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
    · exact eq_of_adj_of_adj_of_reach hT hw hw' hww'
    · exact (eq_of_adj_of_adj_of_reach hT hw' hw hw'w).symm
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hex⟩
    obtain h | ⟨w, hw, hwx⟩ := hex.cases_head
    · exact absurd (h ▸ hx) he
    · exact ⟨w, hw, hx, hwx⟩
  · rintro ⟨w, hw, hx, hwx⟩
    exact ⟨hx, Relation.ReflTransGen.head hw hwx⟩

theorem patristicDistance_self (l : V × V → ℝ) (x : V) : patristicDistance T l x x = 0 := by
  simp [patristicDistance]

theorem patristicDistance_comm (l : V × V → ℝ) (x y : V) :
    patristicDistance T l x y = patristicDistance T l y x := by
  unfold patristicDistance
  simp only [abs_sub_comm]

theorem patristicDistance_nonneg {l : V × V → ℝ} (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e)
    (x y : V) : 0 ≤ patristicDistance T l x y :=
  Finset.sum_nonneg fun e he => mul_nonneg (hl e (Finset.mem_filter.1 he).2) (abs_nonneg _)

theorem patristicDistance_triangle {l : V × V → ℝ}
    (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e) (x y z : V) :
    patristicDistance T l x z ≤ patristicDistance T l x y + patristicDistance T l y z := by
  unfold patristicDistance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hl e (Finset.mem_filter.1 he).2)

open Classical in
/-- **The ends of an arc are at patristic distance its length.** Let $T$ be a finite rooted tree on
a vertex set $V$ with root $r$: a directed graph without directed cycles in which $r$ has no
parent, every other vertex has exactly one parent, and every vertex is reachable from $r$. Give its
arcs real lengths $l_e$, and let $d_T(x, y)$ be the patristic distance, the total length of the
arcs $e = (u', v')$ such that exactly one of $x$ and $y$ is reachable from $v'$ by a directed walk
($v'$ included). For every arc $u \to v$ of $T$, $d_T(u, v) = l_{(u, v)}$.

Source: derived here. -/
theorem patristicDistance_of_adj (hT : T.IsRootedTree r) (l : V × V → ℝ) {u v : V}
    (huv : T.Adj u v) : patristicDistance T l u v = l (u, v) := by
  unfold patristicDistance
  rw [Finset.sum_eq_single_of_mem (u, v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩)]
  · have hvu : ¬ Relation.ReflTransGen T.Adj v u := fun h =>
      hT.1 u (Relation.TransGen.head' huv h)
    simp [hvu, Relation.ReflTransGen.refl]
  · rintro ⟨f₁, f₂⟩ hf hne
    have hf' : T.Adj f₁ f₂ := (Finset.mem_filter.1 hf).2
    -- the arcs above `v` are the arcs above `u` and the arc `u → v`
    have key : Relation.ReflTransGen T.Adj f₂ v ↔ Relation.ReflTransGen T.Adj f₂ u := by
      constructor
      · intro h
        obtain h | ⟨c, hc, hcv⟩ := h.cases_tail
        · subst h
          exact (hne (Prod.ext (parent_eq_of_adj hT hf' huv) rfl)).elim
        · obtain rfl := parent_eq_of_adj hT hcv huv
          exact hc
      · exact fun h => h.tail huv
    simp only [key, sub_self, abs_zero, mul_zero]

/-- **Patristic distances add along directed paths.** Let $T$ be a finite directed graph on a
vertex set $V$, read as a phylogeny whose arcs (branches) point away from the root, with real arc
lengths $l_e$, and let $d_T(x, y)$ be the patristic distance, the total length of the arcs
$e = (u', v')$ such that exactly one of $x$ and $y$ is reachable from $v'$ by a directed walk ($v'$
included). If $v$ is reachable from $u$ and $w$ from $v$ by directed walks, then
$d_T(u, w) = d_T(u, v) + d_T(v, w)$.

Source: derived here. -/
theorem patristicDistance_add_of_reach (l : V × V → ℝ) {u v w : V}
    (huv : Relation.ReflTransGen T.Adj u v) (hvw : Relation.ReflTransGen T.Adj v w) :
    patristicDistance T l u w = patristicDistance T l u v + patristicDistance T l v w := by
  unfold patristicDistance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_add]
  congr 1
  by_cases hu : Relation.ReflTransGen T.Adj e.2 u
  · have hv := hu.trans huv
    simp [hu, hv, hv.trans hvw]
  · by_cases hv : Relation.ReflTransGen T.Adj e.2 v
    · simp [hu, hv, hv.trans hvw]
    · by_cases hw : Relation.ReflTransGen T.Adj e.2 w <;> simp [hu, hv, hw]

end Tree

section Transport

-- **Couplings without two-way crossings.** For a laminar family `D` of sets of vertices (two
-- members that meet are nested) and nonnegative `S` and `Q` of equal total mass, some coupling
-- of `S` and `Q` moves mass across the boundary of each member in one direction only, so that the
-- mass it moves across equals the difference of the masses of the member. The proof moves mass
-- from a vertex charged by `S` to a vertex charged by `Q` inside a smallest member (or the whole
-- vertex set) charged by both, and recurses on the number of charged vertices.
open Classical in
private theorem exists_coupling_laminar {ι : Type*} [Finite ι] (D : ι → Finset V)
    (hD : ∀ i j, (D i ∩ D j).Nonempty → D i ⊆ D j ∨ D j ⊆ D i) (n : ℕ) :
    ∀ S Q : V → ℝ, (∀ x, 0 ≤ S x) → (∀ x, 0 ≤ Q x) → ∑ x, S x = ∑ x, Q x →
      (Finset.univ.filter (fun x => S x ≠ 0)).card +
          (Finset.univ.filter (fun x => Q x ≠ 0)).card = n →
      ∃ π, IsCoupling S Q π ∧ ∀ i, ∑ x, ∑ y, π x y *
        |(if x ∈ D i then (1 : ℝ) else 0) - (if y ∈ D i then (1 : ℝ) else 0)| =
          |∑ x ∈ D i, S x - ∑ x ∈ D i, Q x| := by
  have := Fintype.ofFinite ι
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S Q hS hQ hsum hn
  by_cases hS0 : ∀ x, S x = 0
  · have hQsum : ∑ x, Q x = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun x _ => hS0 x
    have hQ0 : ∀ x, Q x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hQ y).1 hQsum x (Finset.mem_univ x)
    refine ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, fun x => ?_, fun y => ?_⟩, fun i => ?_⟩
    · simp [hS0 x]
    · simp [hQ0 y]
    · simp [hS0, hQ0]
  push Not at hS0
  obtain ⟨x₀, hx₀⟩ := hS0
  have hx₀pos : 0 < S x₀ := lt_of_le_of_ne (hS x₀) (Ne.symm hx₀)
  -- the family, with the whole vertex set added as `none`
  set D' : Option ι → Finset V := fun j => j.elim Finset.univ D with hD'def
  have hD' : ∀ i j, (D i ∩ D' j).Nonempty → D i ⊆ D' j ∨ D' j ⊆ D i := by
    intro i j hij
    cases j with
    | none => exact Or.inl (Finset.subset_univ _)
    | some j => exact hD i j hij
  set P : Option ι → Prop := fun j => 0 < ∑ x ∈ D' j, S x ∧ 0 < ∑ x ∈ D' j, Q x with hPdef
  have hnone : P none := by
    have hpos : 0 < ∑ x, S x :=
      lt_of_lt_of_le hx₀pos (Finset.single_le_sum (fun x _ => hS x) (Finset.mem_univ x₀))
    exact ⟨hpos, hsum ▸ hpos⟩
  obtain ⟨j, hjP, hjmin⟩ := Finset.exists_min_image (Finset.univ.filter P)
    (fun j => (D' j).card) ⟨none, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩⟩
  have hPj : P j := (Finset.mem_filter.1 hjP).2
  obtain ⟨x, hxj, hx⟩ : ∃ x ∈ D' j, (0 : ℝ) < S x :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hPj.1)
  obtain ⟨y, hyj, hy⟩ : ∃ y ∈ D' j, (0 : ℝ) < Q y :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hPj.2)
  -- move the mass `m` from `x` to `y`
  set m := min (S x) (Q y) with hm
  have hmpos : 0 < m := lt_min hx hy
  have hmS : m ≤ S x := min_le_left _ _
  have hmQ : m ≤ Q y := min_le_right _ _
  set S' : V → ℝ := fun z => S z - if z = x then m else 0 with hS'def
  set Q' : V → ℝ := fun z => Q z - if z = y then m else 0 with hQ'def
  have hS' : ∀ z, 0 ≤ S' z := by
    intro z
    by_cases h : z = x
    · subst h
      simp only [hS'def, ite_true]
      linarith
    · simpa [hS'def, h] using hS z
  have hQ' : ∀ z, 0 ≤ Q' z := by
    intro z
    by_cases h : z = y
    · subst h
      simp only [hQ'def, ite_true]
      linarith
    · simpa [hQ'def, h] using hQ z
  have hsum' : ∑ z, S' z = ∑ z, Q' z := by
    simp only [hS'def, hQ'def, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hsum]
  have hsuppS :
      Finset.univ.filter (fun z => S' z ≠ 0) ⊆ Finset.univ.filter (fun z => S z ≠ 0) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    by_cases h : z = x
    · subst h
      exact ne_of_gt hx
    · simpa [hS'def, h] using hz
  have hsuppQ :
      Finset.univ.filter (fun z => Q' z ≠ 0) ⊆ Finset.univ.filter (fun z => Q z ≠ 0) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    by_cases h : z = y
    · subst h
      exact ne_of_gt hy
    · simpa [hQ'def, h] using hz
  have hlt : (Finset.univ.filter (fun z => S' z ≠ 0)).card +
      (Finset.univ.filter (fun z => Q' z ≠ 0)).card < n := by
    rcases min_choice (S x) (Q y) with h | h
    · have hmx : m = S x := hm.trans h
      have hxS' : x ∉ Finset.univ.filter (fun z => S' z ≠ 0) := by
        simp [hS'def, hmx]
      have hxS : x ∈ Finset.univ.filter (fun z => S z ≠ 0) := by
        simp [ne_of_gt hx]
      have h1 := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsuppS).2 ⟨x, hxS, hxS'⟩)
      have h2 := Finset.card_le_card hsuppQ
      omega
    · have hmy : m = Q y := hm.trans h
      have hyQ' : y ∉ Finset.univ.filter (fun z => Q' z ≠ 0) := by
        simp [hQ'def, hmy]
      have hyQ : y ∈ Finset.univ.filter (fun z => Q z ≠ 0) := by
        simp [ne_of_gt hy]
      have h1 := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsuppQ).2 ⟨y, hyQ, hyQ'⟩)
      have h2 := Finset.card_le_card hsuppS
      omega
  obtain ⟨π', hπ', hcross'⟩ := ih _ hlt S' Q' hS' hQ' hsum' rfl
  refine ⟨fun u v => π' u v + if u = x ∧ v = y then m else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v
    have := hπ'.1 u v
    dsimp only
    split_ifs <;> linarith
  · intro u
    rw [Finset.sum_add_distrib, hπ'.2.1 u]
    by_cases hu : u = x
    · subst hu
      simp [hS'def]
    · simp [hS'def, hu]
  · intro v
    rw [Finset.sum_add_distrib, hπ'.2.2 v]
    by_cases hv : v = y
    · subst hv
      simp [hQ'def]
    · simp [hQ'def, hv]
  · intro i
    set c : V → V → ℝ := fun u v =>
      |(if u ∈ D i then (1 : ℝ) else 0) - (if v ∈ D i then (1 : ℝ) else 0)| with hc
    have hsplit : ∑ u, ∑ v, (π' u v + if u = x ∧ v = y then m else 0) * c u v =
        ∑ u, ∑ v, π' u v * c u v + m * c x y := by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      congr 1
      simp [ite_and]
    change ∑ u, ∑ v, (π' u v + if u = x ∧ v = y then m else 0) * c u v = _
    rw [hsplit, hcross' i]
    have hSi : ∑ z ∈ D i, S' z = ∑ z ∈ D i, S z - if x ∈ D i then m else 0 := by
      simp only [hS'def, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have hQi : ∑ z ∈ D i, Q' z = ∑ z ∈ D i, Q z - if y ∈ D i then m else 0 := by
      simp only [hQ'def, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [hSi, hQi]
    by_cases hxi : x ∈ D i <;> by_cases hyi : y ∈ D i
    · simp [hc, hxi, hyi]
    · -- `x` inside, `y` outside: the member is a proper part of `D' j`, so it carries no
      -- `Q`-mass, and its excess `S`-mass is at least `m`
      have hss : D i ⊂ D' j := by
        rcases hD' i j ⟨x, Finset.mem_inter.2 ⟨hxi, hxj⟩⟩ with h | h
        · exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun heq => hyi (heq ▸ hyj)⟩
        · exact absurd (h hyj) hyi
      have hnot : ¬ P (some i) := by
        intro hP
        have h1 := hjmin (some i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩)
        have h2 := Finset.card_lt_card hss
        simp only [hD'def, Option.elim] at h1 h2
        omega
      have hSDi : S x ≤ ∑ z ∈ D i, S z := Finset.single_le_sum (fun z _ => hS z) hxi
      have hQDi : ∑ z ∈ D i, Q z = 0 := by
        have hnn : 0 ≤ ∑ z ∈ D i, Q z := Finset.sum_nonneg fun z _ => hQ z
        by_contra hne
        exact hnot ⟨lt_of_lt_of_le hx hSDi, lt_of_le_of_ne hnn (Ne.symm hne)⟩
      simp only [hc, hxi, hyi, ite_true, ite_false, hQDi, sub_zero]
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ∑ z ∈ D i, S z - m),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ ∑ z ∈ D i, S z)]
      norm_num
    · -- `y` inside, `x` outside: symmetric
      have hss : D i ⊂ D' j := by
        rcases hD' i j ⟨y, Finset.mem_inter.2 ⟨hyi, hyj⟩⟩ with h | h
        · exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun heq => hxi (heq ▸ hxj)⟩
        · exact absurd (h hxj) hxi
      have hnot : ¬ P (some i) := by
        intro hP
        have h1 := hjmin (some i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩)
        have h2 := Finset.card_lt_card hss
        simp only [hD'def, Option.elim] at h1 h2
        omega
      have hQDi : Q y ≤ ∑ z ∈ D i, Q z := Finset.single_le_sum (fun z _ => hQ z) hyi
      have hSDi : ∑ z ∈ D i, S z = 0 := by
        have hnn : 0 ≤ ∑ z ∈ D i, S z := Finset.sum_nonneg fun z _ => hS z
        by_contra hne
        exact hnot ⟨lt_of_le_of_ne hnn (Ne.symm hne), lt_of_lt_of_le hy hQDi⟩
      simp only [hc, hxi, hyi, ite_true, ite_false, hSDi, sub_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ∑ z ∈ D i, Q z - m),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ ∑ z ∈ D i, Q z)]
      norm_num
    · simp [hc, hxi, hyi]

end Transport

section EarthMover

variable {T : Digraph V} [DecidableRel T.Adj] {r : V}

-- The transport cost of a plan for the patristic distance, arc by arc: each arc contributes its
-- length times the mass the plan moves across it.
open Classical in
private theorem transportCost_patristicDistance (l : V × V → ℝ) (π : V → V → ℝ) :
    transportCost (patristicDistance T l) π =
      ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
        l e * ∑ x, ∑ y, π x y * |(if Relation.ReflTransGen T.Adj e.2 x then (1 : ℝ) else 0) -
          (if Relation.ReflTransGen T.Adj e.2 y then (1 : ℝ) else 0)| := by
  unfold transportCost patristicDistance
  simp_rw [Finset.mul_sum]
  calc _ = ∑ x, ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2), ∑ y,
        π x y * (l e * |(if Relation.ReflTransGen T.Adj e.2 x then (1 : ℝ) else 0) -
          (if Relation.ReflTransGen T.Adj e.2 y then (1 : ℝ) else 0)|) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => ?_
        ring

omit [DecidableRel T.Adj] in
-- The vertices below the arcs of a rooted tree form a laminar family.
open Classical in
private theorem below_laminar (hT : T.IsRootedTree r) (e f : V × V)
    (hef : (Finset.univ.filter (Relation.ReflTransGen T.Adj e.2) ∩
      Finset.univ.filter (Relation.ReflTransGen T.Adj f.2)).Nonempty) :
    Finset.univ.filter (Relation.ReflTransGen T.Adj e.2) ⊆
        Finset.univ.filter (Relation.ReflTransGen T.Adj f.2) ∨
      Finset.univ.filter (Relation.ReflTransGen T.Adj f.2) ⊆
        Finset.univ.filter (Relation.ReflTransGen T.Adj e.2) := by
  obtain ⟨z, hz⟩ := hef
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases reach_or_reach hT hz.1 hz.2 with h | h
  · refine Or.inr fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h.trans hx
  · refine Or.inl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h.trans hx

-- **Transport on a rooted tree.** For nonnegative masses `S` and `Q` of equal total on the
-- vertices of a rooted tree with nonnegative arc lengths, the transport costs of the couplings of
-- `S` and `Q` for the patristic distance have least element the sum over the arcs of the length
-- times the difference of the masses below the arc.
open Classical in
private theorem isLeast_transportCost_patristicDistance (hT : T.IsRootedTree r)
    {l : V × V → ℝ} (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e) {S Q : V → ℝ}
    (hS : ∀ x, 0 ≤ S x) (hQ : ∀ x, 0 ≤ Q x) (hsum : ∑ x, S x = ∑ x, Q x) :
    IsLeast {c | ∃ π, IsCoupling S Q π ∧ c = transportCost (patristicDistance T l) π}
      (∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
        l e * |∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2), S x -
          ∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2), Q x|) := by
  constructor
  · obtain ⟨π, hπ, hcross⟩ := exists_coupling_laminar
      (fun e : V × V => Finset.univ.filter (Relation.ReflTransGen T.Adj e.2))
      (below_laminar hT) _ S Q hS hQ hsum rfl
    refine ⟨π, hπ, ?_⟩
    rw [transportCost_patristicDistance]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hcross e]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rintro c ⟨π, hπ, rfl⟩
    rw [transportCost_patristicDistance]
    refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_
      (hl e (Finset.mem_filter.1 he).2)
    have h := bias_le_transportCost hπ
      (f := fun x => if Relation.ReflTransGen T.Adj e.2 x then (1 : ℝ) else 0)
      (d := fun x y => |(if Relation.ReflTransGen T.Adj e.2 x then (1 : ℝ) else 0) -
        (if Relation.ReflTransGen T.Adj e.2 y then (1 : ℝ) else 0)|) fun _ _ => le_rfl
    simpa [bias, transportCost, mul_ite, Finset.sum_filter] using h

-- The mass that the normalized leaf abundances of `a` put below an arc is the descendant
-- proportion of the arc.
open Classical in
private theorem sum_below_leafDistribution (a : V → ℝ≥0) (e : V × V) :
    ∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2),
      (if x ∈ T.leaves then (a x : ℝ) / ∑ y ∈ T.leaves, (a y : ℝ) else 0) =
        descendantProportion T a e := by
  unfold descendantProportion
  rw [Finset.sum_div, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

open Classical in
/-- **Raw weighted UniFrac is an earth mover's distance.** Let $T$ be a finite rooted tree on a
vertex set $V$ with root $r$: a directed graph without directed cycles in which $r$ has no parent,
every other vertex has exactly one parent, and every vertex is reachable from $r$. Its leaves are
the vertices with no outgoing arc. Give its arcs nonnegative lengths $l_e$, and let
$a, b : V \to [0, \infty)$ be the abundance vectors of two samples. Let $S$ and $Q$ be probability
vectors on $V$ (nonnegative, with sum $1$) that normalize the leaf abundances:
$S(x) = a(x) / \sum_{y \text{ a leaf}} a(y)$ for a leaf $x$ and $S(x) = 0$ for any other vertex,
and $Q$ in the same way from $b$ (such $S$ and $Q$ exist exactly when the leaves carry positive
total abundance in each sample). Let $d_T(x, y)$ be the patristic distance, the total length of
the arcs $e = (u, v)$ such that exactly one of $x$ and $y$ is reachable from $v$ by a directed walk
($v$ included). Then the earth mover's distance between $S$ and $Q$ with cost $d_T$, the infimum of
$\sum_{x, y} \pi(x, y) \, d_T(x, y)$ over the couplings $\pi$ of $S$ and $Q$ (nonnegative matrices
on $V \times V$ with row sums $S$ and column sums $Q$), is the raw weighted UniFrac distance

$$d_w(a, b) = \sum_e l_e \, |p_a(e) - p_b(e)|,$$

where the sum runs over the arcs $e = (u, v)$ of $T$ and $p_a(e)$ is the total abundance in $a$ of
the leaves reachable from $v$ divided by the total leaf abundance of $a$, and likewise $p_b(e)$.

Source: [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
characterization of phylogenetic distances* (Background, "Weighted Unifrac", the paragraph after
Eq. (3))][fukuyama2019emphasis], which states, for a phylogenetic tree with branch lengths and
two samples, that weighted UniFrac, the branch sum of its Eq. (2), is also the least work needed
to move the abundances of one sample, placed at the leaves of the tree, onto those of the other;
the source does not prove it, and the proof is derived here. -/
theorem earthmover_patristicDistance_eq_weightedUniFrac (hT : T.IsRootedTree r)
    {l : V × V → ℝ} (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e) (a b : V → ℝ≥0)
    (S Q : {p : V → ℝ // IsDist p})
    (hS : ∀ x, S.1 x = if x ∈ T.leaves then (a x : ℝ) / ∑ y ∈ T.leaves, (a y : ℝ) else 0)
    (hQ : ∀ x, Q.1 x = if x ∈ T.leaves then (b x : ℝ) / ∑ y ∈ T.leaves, (b y : ℝ) else 0) :
    earthmover (patristicDistance T l) S Q = weightedUniFrac T l a b := by
  obtain ⟨⟨π, hπ, hcost⟩, hlow⟩ := isLeast_transportCost_patristicDistance hT hl S.2.1 Q.2.1
    (S.2.2.trans Q.2.2.symm)
  have hbranch : ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      l e * |∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2), S.1 x -
        ∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2), Q.1 x| =
      weightedUniFrac T l a b := by
    unfold weightedUniFrac
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hS, hQ, sum_below_leafDistribution]
  rw [← hbranch]
  refine le_antisymm ?_ (le_earthmover fun π hπ => hlow ⟨π, hπ, rfl⟩)
  rw [hcost]
  exact earthmover_le_transportCost hπ

end EarthMover

section Kantorovich

open MeasureTheory MathlibExt.MeasureTheory.OptimalTransport

variable {T : Digraph V} [DecidableRel T.Adj] {r : V} [MeasurableSpace V]
  [MeasurableSingletonClass V]

-- A coupling of two probability measures on the vertices puts on the points of the square the
-- entries of a coupling, in the sense of matrices, of the masses of the points.
private theorem isCoupling_measureReal {μ ν : ProbabilityMeasure V}
    {π : ProbabilityMeasure (V × V)} (hπ : KantorovichWanted.IsCoupling μ ν π) :
    IsCoupling (fun x => (μ : Measure V).real {x}) (fun y => (ν : Measure V).real {y})
      (fun x y => (π : Measure (V × V)).real {(x, y)}) := by
  obtain ⟨h1, h2⟩ := hπ
  refine ⟨fun x y => measureReal_nonneg, fun x => ?_, fun y => ?_⟩
  · change ∑ y, (π : Measure (V × V)).real {(x, y)} = (μ : Measure V).real {x}
    rw [h1, map_measureReal_apply measurable_fst (measurableSet_singleton x), measureReal_def,
      measure_preimage_fst_singleton_eq_sum, ENNReal.toReal_sum fun y _ => measure_ne_top _ _]
    rfl
  · change ∑ x, (π : Measure (V × V)).real {(x, y)} = (ν : Measure V).real {y}
    rw [h2, map_measureReal_apply measurable_snd (measurableSet_singleton y), measureReal_def,
      measure_preimage_snd_singleton_eq_sum, ENNReal.toReal_sum fun x _ => measure_ne_top _ _]
    rfl

-- The integral of a cost against a probability measure on the square is the transport cost of
-- the matrix of its point masses.
private theorem integral_eq_transportCost (π : ProbabilityMeasure (V × V)) (d : V → V → ℝ) :
    ∫ z, d z.1 z.2 ∂(π : Measure (V × V)) =
      transportCost d (fun x y => (π : Measure (V × V)).real {(x, y)}) := by
  rw [integral_fintype Integrable.of_finite,
    transportCost_eq_sum_prod (ι := V) d fun x y => (π : Measure (V × V)).real {(x, y)}]
  simp only [smul_eq_mul, mul_comm]

-- A coupling, in the sense of matrices, of the point masses of two probability measures on the
-- vertices is the matrix of point masses of a coupling of the two measures: the finite law with
-- these point masses.
private theorem exists_isCoupling_of_isCoupling {μ ν : ProbabilityMeasure V} {M : V → V → ℝ}
    (hM : IsCoupling (fun x => (μ : Measure V).real {x}) (fun y => (ν : Measure V).real {y}) M) :
    ∃ π : ProbabilityMeasure (V × V), KantorovichWanted.IsCoupling μ ν π ∧
      ∀ x y, (π : Measure (V × V)).real {(x, y)} = M x y := by
  obtain ⟨hnn, hrow, hcol⟩ := hM
  have hnn' : ∀ z : V × V, 0 ≤ M z.1 z.2 := fun z => hnn z.1 z.2
  have htot : ∑ z : V × V, M z.1 z.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [sum_measureReal_singleton, Finset.coe_univ]
    simp [measureReal_def]
  have := MathlibExt.Probability.isProbabilityMeasure_weightLaw _ hnn' htot
  let π : ProbabilityMeasure (V × V) :=
    ⟨MathlibExt.Probability.weightLaw fun z : V × V => M z.1 z.2, inferInstance⟩
  have hπreal : ∀ x y, (π : Measure (V × V)).real {(x, y)} = M x y := fun x y =>
    MathlibExt.Probability.measureReal_weightLaw_singleton hnn' (x, y)
  have hπpt : ∀ x y, (π : Measure (V × V)) {(x, y)} = ENNReal.ofReal (M x y) := fun x y => by
    rw [← hπreal, ofReal_measureReal]
  refine ⟨π, ⟨?_, ?_⟩, hπreal⟩
  · refine Measure.ext_iff_singleton.2 fun x => ?_
    have hx : ∑ y, M x y = (μ : Measure V).real {x} := hrow x
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
      measure_preimage_fst_singleton_eq_sum, ← ofReal_measureReal (μ := (μ : Measure V)), ← hx,
      ENNReal.ofReal_sum_of_nonneg fun y _ => hnn x y]
    simp only [hπpt]
  · refine Measure.ext_iff_singleton.2 fun y => ?_
    have hy : ∑ x, M x y = (ν : Measure V).real {y} := hcol y
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
      measure_preimage_snd_singleton_eq_sum, ← ofReal_measureReal (μ := (ν : Measure V)), ← hy,
      ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x y]
    simp only [hπpt]

open Classical in
/-- **Raw weighted UniFrac is the least transport cost between the leaf distributions.** Let $T$
be a finite rooted tree on a vertex set $V$ with root $r$: a directed graph without directed cycles
in which $r$ has no parent, every other vertex has exactly one parent, and every vertex is
reachable from $r$. Its leaves are the vertices with no outgoing arc. Give its arcs nonnegative
lengths $l_e$, give $V$ a measurable structure in which every point is a measurable set, and let
$a, b : V \to [0, \infty)$ be the abundance vectors of two samples. Let $\mu$ and $\nu$ be
probability measures on $V$ that normalize the leaf abundances:
$\mu(\{x\}) = a(x) / \sum_{y \text{ a leaf}} a(y)$ for a leaf $x$ and $\mu(\{x\}) = 0$ for any other
vertex, and $\nu$ in the same way from $b$ (such $\mu$ and $\nu$ exist exactly when the leaves carry
positive total abundance in each sample). Let $d_T(x, y)$ be the patristic distance, the total
length of the arcs $e = (u, v)$ such that exactly one of $x$ and $y$ is reachable from $v$ by a
directed walk ($v$ included). Then, among the transport costs $\int d_T \, d\pi$ of the couplings
$\pi$ of $\mu$ and $\nu$ (the probability measures on $V \times V$ with marginals $\mu$ and $\nu$),
the least is the raw weighted UniFrac distance

$$d_w(a, b) = \sum_e l_e \, |p_a(e) - p_b(e)|,$$

and some coupling attains it, where the sum runs over the arcs $e = (u, v)$ of $T$ and $p_a(e)$ is
the total abundance in $a$ of the leaves reachable from $v$ divided by the total leaf abundance of
$a$, and likewise $p_b(e)$.

Source: [J. Fukuyama, *Emphasis on the deep or shallow parts of the tree provides a new
characterization of phylogenetic distances* (Background, "Weighted Unifrac", the paragraph after
Eq. (3))][fukuyama2019emphasis], which states, for a phylogenetic tree with branch lengths and
two samples, that weighted UniFrac, the branch sum of its Eq. (2), is also the least work needed
to move the abundances of one sample, placed at the leaves of the tree, onto those of the other;
the source does not prove it, and the proof is derived here. -/
theorem isLeast_primalValues_patristicDistance (hT : T.IsRootedTree r) {l : V × V → ℝ}
    (hl : ∀ e : V × V, T.Adj e.1 e.2 → 0 ≤ l e) (a b : V → ℝ≥0) (μ ν : ProbabilityMeasure V)
    (hμ : ∀ x, (μ : Measure V).real {x} =
      if x ∈ T.leaves then (a x : ℝ) / ∑ y ∈ T.leaves, (a y : ℝ) else 0)
    (hν : ∀ x, (ν : Measure V).real {x} =
      if x ∈ T.leaves then (b x : ℝ) / ∑ y ∈ T.leaves, (b y : ℝ) else 0) :
    IsLeast (KantorovichWanted.primalValues μ ν fun z => patristicDistance T l z.1 z.2)
      (weightedUniFrac T l a b) := by
  have hsum : ∑ x, (μ : Measure V).real {x} = ∑ x, (ν : Measure V).real {x} := by
    rw [sum_measureReal_singleton, sum_measureReal_singleton]
    simp [measureReal_def]
  obtain ⟨⟨M, hM, hcost⟩, hlow⟩ := isLeast_transportCost_patristicDistance (l := l) hT hl
    (S := fun x => (μ : Measure V).real {x}) (Q := fun x => (ν : Measure V).real {x})
    (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) hsum
  have hbranch : ∑ e ∈ Finset.univ.filter (fun e : V × V => T.Adj e.1 e.2),
      l e * |∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2), (μ : Measure V).real {x} -
        ∑ x ∈ Finset.univ.filter (Relation.ReflTransGen T.Adj e.2), (ν : Measure V).real {x}| =
      weightedUniFrac T l a b := by
    unfold weightedUniFrac
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hμ, hν, sum_below_leafDistribution]
  rw [← hbranch]
  constructor
  · obtain ⟨π, hπ, hπpt⟩ := exists_isCoupling_of_isCoupling hM
    refine ⟨π, hπ, ?_⟩
    rw [hcost, integral_eq_transportCost]
    congr 1
    funext x y
    exact (hπpt x y).symm
  · rintro c ⟨π, hπ, rfl⟩
    rw [integral_eq_transportCost]
    exact hlow ⟨_, isCoupling_measureReal hπ, rfl⟩

end Kantorovich

end Domains.Biology.Phylogenetics.UniFrac
