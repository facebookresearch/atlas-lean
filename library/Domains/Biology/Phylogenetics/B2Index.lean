/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.Statistics.Measurement.StructuralEquation

/-! # The $B_2$ index of a phylogenetic network

For a finite rooted phylogenetic network, the $B_2$ index is the Shannon entropy, in bits, of
the leaf at which the directed random walk from the root stops, the walk moving at each step to a
child of its current vertex chosen uniformly at random. For every directed graph on a finite
vertex set with a chosen start vertex, this file defines a truncated visit weight of each vertex
and the index built from these weights; on a finite directed acyclic graph the weight of a vertex
is the probability that the walk visits it. It proves the identities that the source states for
the index: the grafting property, the formula for rooted trees, and the identity for a root whose
two children carry disjoint subnetworks.

## Main definitions

* `visitProb G r v`: the truncated visit weight $p_v$ of `v` for the walk on `G` started at `r`,
  the sum over $k < |V|$ of the $(r, v)$ entries of the $k$-th power of the walk's transition
  matrix, that is, the expected number of visits to `v` at the times $0, \dots, |V| - 1$. On an
  acyclic `G` it is the probability that the walk visits `v`.
* `b2Index G r`: $-\sum_\ell p_\ell \log_2 p_\ell$, the sum over the leaves `G.leaves`.
* `IsRootedNetwork G r`: `G` is acyclic, no arc ends at `r` and every vertex is reachable from
  `r`.
* `exitDistribution G hG r`: for an acyclic `G`, the probability mass function $(p_\ell)$ on the
  leaves.
* `graft G₁ ℓ G₂ r₂`: the digraph obtained from `G₁` and `G₂` by identifying `ℓ` with `r₂`.
* `cherry`, `rootJoin G₁ r₁ G₂ r₂`: a root with two leaf children, and the cherry with disjoint
  copies of `G₁` and `G₂` grafted at its two leaves, at `r₁` and `r₂`.

## Main results

* `sum_visitProb_leaves_eq_one`: on an acyclic digraph, the visit probabilities of the leaves
  sum to one.
* `b2Index_eq_shannonEntropy`: on an acyclic digraph, `b2Index G r` is the Shannon entropy in
  bits of `exitDistribution G hG r`.
* `b2Index_graft`: the grafting property. For finite acyclic digraphs $G_1$ and $G_2$, a leaf
  $\ell$ of $G_1$ and a vertex $r_2$ with no parent in $G_2$, the graft $G$ that identifies $\ell$
  with $r_2$ has $B_2(G) = B_2(G_1) + p_\ell B_2(G_2)$; here $B_2(G)$, $B_2(G_1)$ and $p_\ell$
  are taken from a start vertex of $G_1$ and $B_2(G_2)$ from $r_2$.
* `b2Index_eq_sum_of_isRootedTree`: for a rooted tree, $B_2 = \sum_v p_v \log_2 d^+(v)$ over the
  internal vertices, where $p_v$ is the product of $1/d^+(u)$ over the strict ancestors $u$ of
  $v$.
* `b2Index_rootJoin`: for finite acyclic digraphs $G_1$ and $G_2$ with start vertices $r_1$ and
  $r_2$ that have no parents, their root join, a new root whose two children are $r_1$ and $r_2$
  on disjoint copies of $G_1$ and $G_2$, has $B_2 = (B_2(G_1) + B_2(G_2))/2 + 1$, with the index
  of the root join taken from its new root and those of $G_1$ and $G_2$ from $r_1$ and $r_2$.

## Implementation notes

Graphs are Mathlib `Digraph`s on a `Fintype`, so no two arcs join the same ordered pair of
vertices, and the walk moves to each child of its current vertex with the same probability. The
source's walk chooses an outgoing edge uniformly, which is the same walk on such graphs.
Acyclicity, leaves and rooted trees are `Digraph.IsAcyclic`, `Digraph.leaves` and
`Digraph.IsRootedTree`. The truncated visit weights are defined for every digraph by the matrix
sum above; on a digraph with a directed cycle they count repeated visits and can exceed one. On an
acyclic digraph the $(r, v)$ entry of the $k$-th power is the total weight of the directed paths
from `r` to `v` with $k$ arcs, every path has fewer than $|V|$ arcs, and the sum is the
probability that the walk visits `v`; `visitProb_nonneg` and
`sum_visitProb_leaves_eq_one` give the nonnegativity and the total mass one of the exit
distribution. On an acyclic digraph the powers $Q^k$ with $k \ge |V|$ vanish and
$\sum_{k<|V|} Q^k$ inverts $1 - Q$, by `pow_card_eq_zero_of_topologicalOrder` and
`one_sub_mul_sum_pow_of_topologicalOrder`, with the rank that
`Digraph.IsAcyclic.exists_isTopologicalOrder` gives. The graft has vertex type
`V₁ ⊕ {w // w ≠ r₂}`; the root join is built from the cherry by two grafts, so its identity is a
consequence of the grafting property, as in the source.

## References

* [F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu,
  *The $B_2$ index of galled trees*][bienvenu2026galled]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.B2Index

open Finset Real

section Acyclic

variable {V : Type*} {G : Digraph V}

open Classical in
-- On an acyclic digraph, the number of strict ancestors increases along every arc.
private lemma card_ancestors_lt [Fintype V] (hG : G.IsAcyclic) {u w : V} (h : G.Adj u w) :
    #{x | Relation.TransGen G.Adj x u} < #{x | Relation.TransGen G.Adj x w} := by
  have hsub : insert u (univ.filter fun y => Relation.TransGen G.Adj y u) ⊆
      univ.filter fun y => Relation.TransGen G.Adj y w := by
    intro y hy
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hy ⊢
    rcases hy with rfl | hy
    · exact Relation.TransGen.single h
    · exact hy.tail h
  have hnot : u ∉ univ.filter fun y => Relation.TransGen G.Adj y u := by simpa using hG u
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot] at this
  omega

end Acyclic

section Walk

variable {V : Type*} [Fintype V]

/-- **Visit probabilities of the directed random walk.** Let $G$ be a directed graph on a finite
vertex set $V$ with $n$ elements and let $r \in V$. For $u \in V$ write $d^+(u)$ for the number of
children of $u$, the vertices $w$ with an arc $u \to w$, and let $Q$ be the $V \times V$ matrix
with $Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and $Q_{uw} = 0$ otherwise. The visit probability
of $v \in V$ is

$$p_v = \sum_{k=0}^{n-1} (Q^k)_{rv},$$

where $Q^0$ is the identity matrix. When $G$ has no directed cycle, $p_v$ is read as the
probability that the walk on $G$ started at $r$ passes through $v$: from its current
vertex $u$ the walk moves to each child of $u$ with probability $1/d^+(u)$, and it stops at a
vertex without children. For a graph with a directed cycle the formula is read as written.

Source: introduced here, for the visit probabilities of [F. Bienvenu, J.-J. Duchamps, M. Fuchs
and T.-C. Yu, *The $B_2$ index of galled trees* (§1.2, p. 4)][bienvenu2026galled], which are
defined there for a finite phylogenetic network and the walk from its root that follows an
outgoing edge chosen uniformly at random at each step. -/
noncomputable def visitProb [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (r v : V) : ℝ :=
  ∑ k ∈ range (Fintype.card V),
    (Matrix.of (fun u w => if G.Adj u w then (#{x | G.Adj u x} : ℝ)⁻¹ else 0) ^ k) r v

/-- **$B_2$ index.** Let $G$ be a directed graph on a finite vertex set $V$ with $n$ elements and
let $r \in V$. A leaf of $G$ is a vertex without children. For $u \in V$ let $d^+(u)$ be the number
of children of $u$ (the vertices $w$ with an arc $u \to w$), let $Q$ be the $V \times V$ matrix
with $Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and $Q_{uw} = 0$ otherwise, and let
$p_v = \sum_{k=0}^{n-1} (Q^k)_{rv}$, where $Q^0$ is the identity matrix. The $B_2$ index of $G$
from $r$ is

$$B_2(G) = -\sum_{\ell} p_\ell \log_2 p_\ell,$$

the sum over the leaves $\ell$ of $G$, where a term with $p_\ell = 0$ is $0$. When $G$ has no
directed cycle, $(p_\ell)$ is read as the law of the leaf at which the walk on $G$ started at $r$,
moving at each step to a child of its current vertex chosen uniformly at random, stops, and
$B_2(G)$ as the Shannon entropy of that law in bits. For a graph with a directed cycle the
formula is read as written.

Source: introduced here, for the $B_2$ index of [F. Bienvenu, J.-J. Duchamps, M. Fuchs and
T.-C. Yu, *The $B_2$ index of galled trees* (Definition 1.2, p. 4)][bienvenu2026galled], which is
defined there for a finite phylogenetic network, with the walk started at its root. -/
noncomputable def b2Index [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (r : V) : ℝ :=
  -∑ v ∈ G.leaves, visitProb G r v * logb 2 (visitProb G r v)

variable (G : Digraph V) [DecidableRel G.Adj]

-- The transition weights of the directed random walk.
private noncomputable def trans (u w : V) : ℝ :=
  if G.Adj u w then (#{x | G.Adj u x} : ℝ)⁻¹ else 0

private lemma mem_leaves_iff_card {u : V} : u ∈ G.leaves ↔ #{w | G.Adj u w} = 0 := by
  rw [Digraph.mem_leaves, card_filter_eq_zero_iff]
  simp

private lemma trans_nonneg (u w : V) : 0 ≤ trans G u w := by
  unfold trans
  split_ifs <;> positivity

private lemma adj_of_trans_ne_zero {u w : V} (h : trans G u w ≠ 0) : G.Adj u w := by
  by_contra hc
  exact h (by simp [trans, hc])

variable [DecidableEq V]

private lemma sum_trans (u : V) : ∑ w, trans G u w = if u ∈ G.leaves then 0 else 1 := by
  simp only [trans]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : u ∈ G.leaves
  · rw [ite_eq_left h, (mem_leaves_iff_card G).mp h]
    simp
  · rw [ite_eq_right h]
    exact mul_inv_cancel₀ (by exact_mod_cast (mem_leaves_iff_card G).not.mp h)

private lemma visitProb_eq_trans (r v : V) :
    visitProb G r v = ∑ k ∈ range (Fintype.card V), (Matrix.of (trans G) ^ k) r v := rfl

-- The truncated visit weights are nonnegative, on every digraph.
lemma visitProb_nonneg (r v : V) : 0 ≤ visitProb G r v := by
  rw [visitProb_eq_trans]
  exact sum_nonneg fun k _ => Matrix.pow_apply_nonneg (trans_nonneg G) k r v

variable {G}

-- On an acyclic digraph, a topological order gives a rank `ord < |V|` that decreases along every
-- arc with a nonzero transition weight, as `pow_card_eq_zero_of_topologicalOrder` and
-- `one_sub_mul_sum_pow_of_topologicalOrder` require.
omit [DecidableEq V] in
private lemma exists_rank_trans (hG : G.IsAcyclic) : ∃ ord : V → ℕ,
    (∀ v, ord v < Fintype.card V) ∧ ∀ i j, Matrix.of (trans G) i j ≠ 0 → ord j < ord i := by
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  refine ⟨fun v => Fintype.card V - 1 - σ v, fun v => ?_, fun i j hij => ?_⟩
  · have := (σ v).isLt
    simp only
    omega
  · have h1 := hσ (adj_of_trans_ne_zero G hij)
    have h2 := (σ j).isLt
    simp only
    omega

private lemma visitProb_eq_sum_pow (r v : V) :
    visitProb G r v = (∑ k ∈ range (Fintype.card V), Matrix.of (trans G) ^ k) r v := by
  rw [visitProb_eq_trans, Matrix.sum_apply]

private lemma visitProb_eq_trans_rec (hG : G.IsAcyclic) (r w : V) :
    visitProb G r w = (if w = r then 1 else 0) + ∑ u, visitProb G r u * trans G u w := by
  obtain ⟨ord, hord, hB⟩ := exists_rank_trans hG
  have h := congrFun (congrFun
    (MathlibExt.Probability.Statistics.Measurement.one_sub_mul_sum_pow_of_topologicalOrder
      (Matrix.of (trans G)) ord hord hB).2 r) w
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply] at h
  simp only [Matrix.of_apply] at h
  simp only [visitProb_eq_sum_pow]
  by_cases hrw : r = w
  · subst hrw
    simp only [ite_true] at h ⊢
    linarith
  · simp only [ite_eq_right hrw, ite_eq_right (Ne.symm hrw)] at h ⊢
    linarith

-- On an acyclic digraph, the visit probabilities from `r` satisfy
-- `p w = [w = r] + ∑ u, p u * Q u w`, where `Q u w = 1 / d⁺(u)` for an arc `u → w` and `0`
-- otherwise.
lemma visitProb_eq (hG : G.IsAcyclic) (r w : V) :
    visitProb G r w = (if w = r then 1 else 0) +
      ∑ u, visitProb G r u * (if G.Adj u w then (#{x | G.Adj u x} : ℝ)⁻¹ else 0) :=
  visitProb_eq_trans_rec hG r w

private lemma visitProb_unique_trans (hG : G.IsAcyclic) {r : V} (x : V → ℝ)
    (hx : ∀ w, x w = (if w = r then 1 else 0) + ∑ u, x u * trans G u w) (w : V) :
    x w = visitProb G r w := by
  obtain ⟨ord, hord, hB⟩ := exists_rank_trans hG
  have h1 : Matrix.vecMul x (1 - Matrix.of (trans G)) = Pi.single r 1 := by
    funext v
    have := hx v
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite,
      mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, Pi.single_apply,
      Matrix.of_apply]
    linarith
  have h2 : x = Matrix.vecMul (Pi.single r 1)
      (∑ k ∈ range (Fintype.card V), Matrix.of (trans G) ^ k) := by
    rw [← h1, Matrix.vecMul_vecMul,
      (MathlibExt.Probability.Statistics.Measurement.one_sub_mul_sum_pow_of_topologicalOrder
        (Matrix.of (trans G)) ord hord hB).1, Matrix.vecMul_one]
  rw [h2, visitProb_eq_sum_pow]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

-- On an acyclic digraph, the visit probabilities from `r` are the only solution `x` of
-- `x w = [w = r] + ∑ u, x u * Q u w`, where `Q u w = 1 / d⁺(u)` for an arc `u → w` and `0`
-- otherwise.
lemma visitProb_unique (hG : G.IsAcyclic) {r : V} (x : V → ℝ)
    (hx : ∀ w, x w = (if w = r then 1 else 0) +
      ∑ u, x u * (if G.Adj u w then (#{y | G.Adj u y} : ℝ)⁻¹ else 0)) (w : V) :
    x w = visitProb G r w :=
  visitProb_unique_trans hG x hx w

-- On an acyclic digraph, the visit probability of a start vertex without parents is one.
lemma visitProb_self (hG : G.IsAcyclic) {r : V} (hr : ∀ u, ¬ G.Adj u r) :
    visitProb G r r = 1 := by
  rw [visitProb_eq hG]
  simp [hr]

/-- **The exit probabilities sum to one.** Let $G$ be a directed graph without directed cycles on
a finite vertex set $V$ with $n$ elements and let $r \in V$. For $u \in V$ let $d^+(u)$ be the
number of children of $u$, let $Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and $Q_{uw} = 0$
otherwise, and let $p_v = \sum_{k=0}^{n-1} (Q^k)_{rv}$, where $Q^0$ is the identity matrix. Then
the sum of $p_\ell$ over the leaves $\ell$ of $G$ (its vertices without children) is $1$.

Source: [F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(§1.2, p. 4)][bienvenu2026galled], which states it for a finite phylogenetic network, with the
walk started at its root. -/
theorem sum_visitProb_leaves_eq_one (hG : G.IsAcyclic) (r : V) :
    ∑ v ∈ G.leaves, visitProb G r v = 1 := by
  set a : ℕ → ℝ := fun k => ∑ v, (Matrix.of (trans G) ^ k) r v with ha
  have hstep : ∀ k, ∑ v ∈ G.leaves, (Matrix.of (trans G) ^ k) r v = a k - a (k + 1) := by
    intro k
    have h1 : a (k + 1) = ∑ u ∈ G.leavesᶜ, (Matrix.of (trans G) ^ k) r u := by
      simp only [ha, pow_succ, Matrix.mul_apply, Matrix.of_apply]
      rw [sum_comm, ← sum_add_sum_compl G.leaves]
      have h2 : ∀ u ∈ G.leaves, ∑ w, (Matrix.of (trans G) ^ k) r u * trans G u w = 0 := by
        intro u hu
        rw [← mul_sum, sum_trans, ite_eq_left hu, mul_zero]
      rw [sum_eq_zero h2, zero_add]
      refine sum_congr rfl fun u hu => ?_
      rw [← mul_sum, sum_trans, ite_eq_right (mem_compl.mp hu), mul_one]
    rw [h1, ha]
    simp only
    rw [← sum_add_sum_compl G.leaves]
    ring
  simp only [visitProb_eq_trans]
  rw [sum_comm]
  simp only [hstep]
  rw [sum_range_sub']
  have h0 : a 0 = 1 := by simp [ha, Matrix.one_apply]
  have hN : a (Fintype.card V) = 0 := by
    obtain ⟨ord, hord, hB⟩ := exists_rank_trans hG
    have h0 := MathlibExt.Probability.Statistics.Measurement.pow_card_eq_zero_of_topologicalOrder
      (Matrix.of (trans G)) ord hord hB
    simp only [ha, h0, Matrix.zero_apply, sum_const_zero]
  rw [h0, hN, sub_zero]

variable (G) in
-- The `B₂` index through `negMulLog`: `b2Index G r = (∑ ℓ ∈ G.leaves, negMulLog (p ℓ)) / log 2`.
lemma b2Index_eq_sum_negMulLog (r : V) :
    b2Index G r = (∑ v ∈ G.leaves, negMulLog (visitProb G r v)) / log 2 := by
  rw [b2Index, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [negMulLog, logb]
  ring

end Walk

section Exit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- **Exit distribution of the directed random walk.** Let $G$ be a directed graph without directed
cycles on a finite vertex set $V$ with $n$ elements, and let $r \in V$. For $u \in V$ let $d^+(u)$
be the number of children of $u$, let $Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and
$Q_{uw} = 0$ otherwise, and let $p_v = \sum_{k=0}^{n-1} (Q^k)_{rv}$, where $Q^0$ is the identity
matrix. The exit distribution is the probability mass function on the leaves of $G$ (its vertices
without children) that gives each leaf $\ell$ the mass $p_\ell$, the probability that the walk
on $G$ started at $r$, which moves at each step to a child of its current vertex chosen uniformly
at random, stops at $\ell$.

Source: introduced here, for the distribution $(p_\ell)$ on the leaves of
[F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(§1.2, p. 4)][bienvenu2026galled], which is defined there for a finite phylogenetic network,
with the walk started at its root. -/
noncomputable def exitDistribution (hG : G.IsAcyclic) (r : V) : PMF G.leaves :=
  PMF.ofFintype (fun ℓ => ENNReal.ofReal (visitProb G r ℓ)) (by
    have h : ∑ ℓ : G.leaves, visitProb G r ℓ = 1 := by
      rw [sum_coe_sort G.leaves (visitProb G r)]
      exact sum_visitProb_leaves_eq_one hG r
    rw [← ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun ℓ : G.leaves => visitProb G r ℓ)
      (fun ℓ _ => visitProb_nonneg G r ℓ), h, ENNReal.ofReal_one])

/-- **The $B_2$ index is the entropy of the exit distribution.** Let $G$ be a directed graph
without directed cycles on a finite vertex set $V$ with $n$ elements, and let $r \in V$. For
$u \in V$ let $d^+(u)$ be the number of children of $u$, let $Q_{uw} = 1/d^+(u)$ if $u \to w$ is
an arc and $Q_{uw} = 0$ otherwise, and let $p_v = \sum_{k=0}^{n-1} (Q^k)_{rv}$, where $Q^0$ is the
identity matrix. Then $B_2(G) = -\sum_\ell p_\ell \log_2 p_\ell$, the sum over the leaves $\ell$ of
$G$ (its vertices without children), equals the Shannon entropy in bits
$H(\pi) = -\sum_\ell \pi(\ell) \log_2 \pi(\ell)$ of the probability mass function $\pi$ on the
leaves with $\pi(\ell) = p_\ell$, where a term with mass $0$ is $0$.

Source: [F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(Definition 1.2, p. 4)][bienvenu2026galled], which defines $B_2(G)$, for a finite phylogenetic
network $G$, as this entropy. -/
theorem b2Index_eq_shannonEntropy (hG : G.IsAcyclic) (r : V) :
    b2Index G r = InformationTheory.shannonEntropy (exitDistribution G hG r) := by
  rw [b2Index_eq_sum_negMulLog, InformationTheory.shannonEntropy]
  congr 1
  rw [← sum_coe_sort G.leaves]
  refine sum_congr rfl fun ℓ _ => ?_
  simp [exitDistribution, PMF.ofFintype_apply, ENNReal.toReal_ofReal (visitProb_nonneg G r ℓ)]

end Exit


section Tree

/-- **Rooted phylogenetic network.** A directed graph $G$ on a vertex set $V$ is a rooted
phylogenetic network with root $r \in V$ if it has no directed cycle, no arc of $G$ ends at $r$,
and every vertex of $G$ is reachable from $r$ by a directed path (the path of length zero for
$r$ itself). Its leaves are its vertices without children.

Source: introduced here, for the phylogenetic networks of [F. Bienvenu, J.-J. Duchamps,
M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(§1.2, Definition 1.1, pp. 3–4)][bienvenu2026galled], which are defined there as countable,
locally finite directed acyclic graphs with a unique vertex of in-degree $0$, the root, from
which every vertex is reachable. -/
structure IsRootedNetwork {V : Type*} (G : Digraph V) (r : V) : Prop where
  /-- No vertex lies on a directed cycle. -/
  isAcyclic : G.IsAcyclic
  /-- No arc ends at the root. -/
  root_no_parent : ∀ u, ¬ G.Adj u r
  /-- Every vertex can be reached from the root by a directed path. -/
  reachable : ∀ v, Relation.ReflTransGen G.Adj r v

-- A rooted tree is a rooted phylogenetic network.
lemma IsRootedNetwork.of_isRootedTree {V : Type*} {G : Digraph V} {r : V}
    (h : G.IsRootedTree r) : IsRootedNetwork G r :=
  ⟨h.1, h.2.1, h.2.2.2⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {r : V}

open Classical in
/-- **$B_2$ index of a rooted tree.** Let $G$ be a directed graph on a finite vertex set $V$ with
$n$ elements that is a rooted tree with root $r \in V$: $G$ has no directed cycle, no arc ends at
$r$, every other vertex has exactly one parent, and every vertex is reachable from $r$ by a
directed path. For $u \in V$ let $d^+(u)$ be the number of children of $u$, let
$Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and $Q_{uw} = 0$ otherwise, and let
$p_v = \sum_{k=0}^{n-1} (Q^k)_{rv}$, where $Q^0$ is the identity matrix (the chance that the walk
started at $r$, moving at each step to a child chosen uniformly at random, visits $v$). Then
$p_v = \prod_u d^+(u)^{-1}$ for every vertex $v$, the product over the strict ancestors $u$ of $v$
(the vertices from which a directed path of positive length leads to $v$), and

$$B_2(G) = -\sum_\ell p_\ell \log_2 p_\ell = \sum_v \Big(\prod_u d^+(u)^{-1}\Big) \log_2 d^+(v),$$

where the first sum is over the leaves $\ell$ (the vertices without children), the second over
the internal vertices $v$ (those with $d^+(v) \ge 1$), and the product over the strict ancestors
$u$ of $v$.

Source: [F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(Corollary A.26, p. 45)][bienvenu2026galled], which states it for trees. -/
theorem b2Index_eq_sum_of_isRootedTree (hG : G.IsRootedTree r) :
    (∀ v, visitProb G r v = ∏ u with Relation.TransGen G.Adj u v, (#{w | G.Adj u w} : ℝ)⁻¹) ∧
      b2Index G r = ∑ v ∈ G.leavesᶜ,
        (∏ u with Relation.TransGen G.Adj u v, (#{w | G.Adj u w} : ℝ)⁻¹) *
          logb 2 #{w | G.Adj v w} := by
  obtain ⟨hac, hroot0, hpar, hreach⟩ := hG
  have hrec : ∀ v u, v ≠ r → G.Adj u v → (∀ u', G.Adj u' v → u' = u) →
      visitProb G r v = visitProb G r u * (#{w | G.Adj u w} : ℝ)⁻¹ := by
    intro v u hv hu huniq
    rw [visitProb_eq hac r v, ite_eq_right hv, zero_add, sum_eq_single u]
    · simp [hu]
    · intro b _ hb
      simp [show ¬ G.Adj b v from fun h => hb (huniq b h)]
    · simp
  have hroot : visitProb G r r = 1 := visitProb_self hac hroot0
  have hprod : ∀ v, visitProb G r v =
      ∏ u with Relation.TransGen G.Adj u v, (#{w | G.Adj u w} : ℝ)⁻¹ := by
    suffices h : ∀ n v, #{u | Relation.TransGen G.Adj u v} = n →
        visitProb G r v = ∏ u with Relation.TransGen G.Adj u v, (#{w | G.Adj u w} : ℝ)⁻¹ from
      fun v => h _ v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn
      by_cases hv : v = r
      · subst hv
        have : (univ.filter fun u => Relation.TransGen G.Adj u v) = ∅ := by
          rw [filter_eq_empty_iff]
          intro u _ h
          obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp h
          exact hroot0 b hb
        rw [this, prod_empty, hroot]
      · obtain ⟨u, hu, huniq⟩ := hpar v hv
        have hA : (univ.filter fun x => Relation.TransGen G.Adj x v) =
            insert u (univ.filter fun x => Relation.TransGen G.Adj x u) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro h
            obtain ⟨b, hxb, hb⟩ := Relation.TransGen.tail'_iff.mp h
            rw [huniq b hb] at hxb
            exact (Relation.reflTransGen_iff_eq_or_transGen.mp hxb).imp Eq.symm id
          · rintro (rfl | h)
            · exact Relation.TransGen.single hu
            · exact h.tail hu
        have hnot : u ∉ univ.filter fun x => Relation.TransGen G.Adj x u := by simpa using hac u
        rw [hrec v u hv hu huniq, ih _ (hn ▸ card_ancestors_lt hac hu) u rfl, hA,
          prod_insert hnot, mul_comm]
  refine ⟨hprod, ?_⟩
  -- For each vertex `v`, the entropy terms of its children add up to the term of `v` plus
  -- `p_v log d⁺(v)`; summing over `v` telescopes, each vertex other than the root being a child
  -- of exactly one vertex.
  have hchild : ∀ v, ∑ c with G.Adj v c, negMulLog (visitProb G r c) =
      if v ∈ G.leaves then 0
      else negMulLog (visitProb G r v) + visitProb G r v * log #{w | G.Adj v w} := by
    intro v
    have hc : ∀ c ∈ (univ.filter fun c => G.Adj v c),
        visitProb G r c = visitProb G r v * (#{w | G.Adj v w} : ℝ)⁻¹ := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      have hcr : c ≠ r := by
        rintro rfl
        exact hroot0 v hc
      obtain ⟨u, hu, huniq⟩ := hpar c hcr
      obtain rfl : v = u := huniq v hc
      exact hrec c v hcr hu huniq
    rw [sum_congr rfl fun c h => by rw [hc c h], sum_const, nsmul_eq_mul]
    split_ifs with h0
    · have : (univ.filter fun w => G.Adj v w) = ∅ := by
        rw [filter_eq_empty_iff]
        exact fun w _ => Digraph.mem_leaves.mp h0 w
      simp [this]
    · have hd : (#{w | G.Adj v w} : ℝ) ≠ 0 := by
        have : ∃ w, G.Adj v w := by simpa [Digraph.mem_leaves] using h0
        obtain ⟨w, hw⟩ := this
        exact_mod_cast (card_pos.mpr ⟨w, by simpa using hw⟩).ne'
      rw [negMulLog_mul, negMulLog, negMulLog, log_inv]
      field_simp
  have hswap : ∑ v, ∑ c with G.Adj v c, negMulLog (visitProb G r c) =
      ∑ c, negMulLog (visitProb G r c) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_filter, sum_const]
    by_cases hc : c = r
    · subst hc
      have : (univ.filter fun u => G.Adj u c) = ∅ := by
        rw [filter_eq_empty_iff]
        exact fun u _ => hroot0 u
      simp [this, hroot]
    · obtain ⟨u, hu, huniq⟩ := hpar c hc
      have : (univ.filter fun u => G.Adj u c) = {u} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨huniq x, fun h => h ▸ hu⟩
      simp [this]
  have htel : ∑ v ∈ G.leaves, negMulLog (visitProb G r v) =
      ∑ v ∈ G.leavesᶜ, visitProb G r v * log #{w | G.Adj v w} := by
    have h1 := hswap
    simp only [hchild] at h1
    rw [← sum_add_sum_compl G.leaves, ← sum_add_sum_compl G.leaves
      (fun c => negMulLog (visitProb G r c))] at h1
    rw [sum_congr rfl (fun v hv => ite_eq_left hv),
      sum_congr rfl (fun v hv => ite_eq_right (mem_compl.mp hv)), sum_const_zero, zero_add,
      sum_add_distrib] at h1
    linarith
  rw [b2Index_eq_sum_negMulLog, htel, sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [hprod v, logb, mul_div_assoc]

end Tree

section Graft

variable {V₁ V₂ : Type*}

/-- **Grafting a digraph at a vertex.** Let $G_1$ be a directed graph on a vertex set $V_1$ with a
vertex $\ell$, and let $G_2$ be a directed graph on a vertex set $V_2$ with a vertex $r_2$. The
graft of $G_2$ on $G_1$ at $\ell$ identifies $\ell$ with $r_2$: its vertex set is
$V_1 \sqcup (V_2 \setminus \{r_2\})$, and its arcs are the arcs of $G_1$ together with the arcs of
$G_2$, in which $r_2$ is replaced by $\ell$.

Source: introduced here, for the grafting operation of [F. Bienvenu, J.-J. Duchamps, M. Fuchs
and T.-C. Yu, *The $B_2$ index of galled trees* (Proposition 1.3, p. 4)][bienvenu2026galled],
which identifies a leaf $\ell$ of a finite phylogenetic network $G_1$ with the root of a finite
phylogenetic network $G_2$. -/
def graft (G₁ : Digraph V₁) (ℓ : V₁) (G₂ : Digraph V₂) (r₂ : V₂) :
    Digraph (V₁ ⊕ {w : V₂ // w ≠ r₂}) where
  Adj
    | .inl a, .inl b => G₁.Adj a b ∨ (a = ℓ ∧ b = ℓ ∧ G₂.Adj r₂ r₂)
    | .inl a, .inr w => a = ℓ ∧ G₂.Adj r₂ w.1
    | .inr u, .inl b => b = ℓ ∧ G₂.Adj u.1 r₂
    | .inr u, .inr w => G₂.Adj u.1 w.1

instance instDecidableRelGraftAdj (G₁ : Digraph V₁) [DecidableRel G₁.Adj] [DecidableEq V₁]
    (ℓ : V₁) (G₂ : Digraph V₂) [DecidableRel G₂.Adj] (r₂ : V₂) :
    DecidableRel (graft G₁ ℓ G₂ r₂).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G₁.Adj a b ∨ (a = ℓ ∧ b = ℓ ∧ G₂.Adj r₂ r₂)))
  | .inl a, .inr w => inferInstanceAs (Decidable (a = ℓ ∧ G₂.Adj r₂ w.1))
  | .inr u, .inl b => inferInstanceAs (Decidable (b = ℓ ∧ G₂.Adj u.1 r₂))
  | .inr u, .inr w => inferInstanceAs (Decidable (G₂.Adj u.1 w.1))

variable {G₁ : Digraph V₁} {ℓ : V₁} {G₂ : Digraph V₂} {r₂ : V₂}

@[simp] lemma graft_adj_inl_inl (a b : V₁) :
    (graft G₁ ℓ G₂ r₂).Adj (.inl a) (.inl b) ↔ G₁.Adj a b ∨ (a = ℓ ∧ b = ℓ ∧ G₂.Adj r₂ r₂) :=
  Iff.rfl

@[simp] lemma graft_adj_inl_inr (a : V₁) (w : {w : V₂ // w ≠ r₂}) :
    (graft G₁ ℓ G₂ r₂).Adj (.inl a) (.inr w) ↔ a = ℓ ∧ G₂.Adj r₂ w.1 := Iff.rfl

@[simp] lemma graft_adj_inr_inl (u : {w : V₂ // w ≠ r₂}) (b : V₁) :
    (graft G₁ ℓ G₂ r₂).Adj (.inr u) (.inl b) ↔ b = ℓ ∧ G₂.Adj u.1 r₂ := Iff.rfl

@[simp] lemma graft_adj_inr_inr (u w : {w : V₂ // w ≠ r₂}) :
    (graft G₁ ℓ G₂ r₂).Adj (.inr u) (.inr w) ↔ G₂.Adj u.1 w.1 := Iff.rfl

-- The graft of two finite acyclic digraphs, at a vertex `r₂` with no parent in the second, is
-- acyclic.
lemma graft_isAcyclic [Finite V₁] [Finite V₂] (hG₁ : G₁.IsAcyclic) (hG₂ : G₂.IsAcyclic)
    (hr₂ : ∀ u, ¬ G₂.Adj u r₂) : (graft G₁ ℓ G₂ r₂).IsAcyclic := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  let ρ₁ : V₁ → ℕ := fun v => #{x | Relation.TransGen G₁.Adj x v}
  let ρ₂ : V₂ → ℕ := fun v => #{x | Relation.TransGen G₂.Adj x v}
  let ρ : V₁ ⊕ {w : V₂ // w ≠ r₂} → ℕ := fun x => match x with
    | .inl a => ρ₁ a
    | .inr w => ρ₁ ℓ + 1 + ρ₂ w.1
  -- The rank `ρ` increases along every arc of the graft, so its arcs are well founded.
  have hρ : ∀ x y, (graft G₁ ℓ G₂ r₂).Adj x y → ρ x < ρ y := by
    rintro (a | u) (b | w) h
    · rcases h with h | ⟨-, -, h⟩
      · exact card_ancestors_lt hG₁ h
      · exact absurd h (hr₂ _)
    · obtain ⟨rfl, -⟩ := h
      change ρ₁ a < ρ₁ a + 1 + ρ₂ w.1
      omega
    · exact absurd h.2 (hr₂ _)
    · change ρ₁ ℓ + 1 + ρ₂ u.1 < ρ₁ ℓ + 1 + ρ₂ w.1
      exact Nat.add_lt_add_left (card_ancestors_lt hG₂ (show G₂.Adj u.1 w.1 from h)) _
  exact Digraph.isAcyclic_iff_wellFounded.mpr
    (Subrelation.wf (fun {x y} h => hρ x y h) (InvImage.wf ρ wellFounded_lt))

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableRel G₁.Adj]
  [DecidableRel G₂.Adj]

private lemma card_graft_inl_of_ne {a : V₁} (ha : a ≠ ℓ) :
    #{y | (graft G₁ ℓ G₂ r₂).Adj (.inl a) y} = #{b | G₁.Adj a b} := by
  simp only [card_filter, Fintype.sum_sum_type, graft_adj_inl_inl, graft_adj_inl_inr, ha,
    false_and, or_false, ite_false, sum_const_zero, add_zero]

private lemma card_graft_inl_self (hℓ : ℓ ∈ G₁.leaves) (hr₂ : ∀ u, ¬ G₂.Adj u r₂) :
    #{y | (graft G₁ ℓ G₂ r₂).Adj (.inl ℓ) y} = #{w | G₂.Adj r₂ w} := by
  simp only [card_filter, Fintype.sum_sum_type, graft_adj_inl_inl, graft_adj_inl_inr,
    Digraph.mem_leaves.mp hℓ, hr₂, and_false, or_false, ite_false, sum_const_zero, zero_add,
    true_and]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun w => if G₂.Adj r₂ w then 1 else 0) r₂]
  simp [hr₂]

private lemma card_graft_inr (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (u : {u : V₂ // u ≠ r₂}) :
    #{y | (graft G₁ ℓ G₂ r₂).Adj (.inr u) y} = #{w | G₂.Adj u.1 w} := by
  simp only [card_filter, Fintype.sum_sum_type, graft_adj_inr_inl, graft_adj_inr_inr, hr₂,
    and_false, ite_false, sum_const_zero, zero_add]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun w => if G₂.Adj u.1 w then 1 else 0) r₂]
  simp [hr₂]

private lemma trans_graft_inl_inl (hℓ : ℓ ∈ G₁.leaves) (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (a b : V₁) :
    trans (graft G₁ ℓ G₂ r₂) (.inl a) (.inl b) = trans G₁ a b := by
  simp only [trans, graft_adj_inl_inl, hr₂, and_false, or_false]
  split_ifs with h
  · rw [card_graft_inl_of_ne (by rintro rfl; exact Digraph.mem_leaves.mp hℓ b h)]
  · rfl

private lemma trans_graft_inl_inr (hℓ : ℓ ∈ G₁.leaves) (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (a : V₁)
    (w : {w : V₂ // w ≠ r₂}) :
    trans (graft G₁ ℓ G₂ r₂) (.inl a) (.inr w) = if a = ℓ then trans G₂ r₂ w.1 else 0 := by
  simp only [trans, graft_adj_inl_inr]
  by_cases ha : a = ℓ
  · subst ha
    simp only [true_and, ite_true]
    rw [card_graft_inl_self hℓ hr₂]
  · simp [ha]

private lemma trans_graft_inr_inl (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (u : {u : V₂ // u ≠ r₂}) (b : V₁) :
    trans (graft G₁ ℓ G₂ r₂) (.inr u) (.inl b) = 0 := by
  simp [trans, hr₂]

private lemma trans_graft_inr_inr (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (u w : {u : V₂ // u ≠ r₂}) :
    trans (graft G₁ ℓ G₂ r₂) (.inr u) (.inr w) = trans G₂ u.1 w.1 := by
  simp only [trans, graft_adj_inr_inr, card_graft_inr hr₂]

-- Visit probabilities of a graft: for acyclic `G₁` and `G₂`, a leaf `ℓ` of `G₁` and a vertex `r₂`
-- of `G₂` without parents, the walk on the graft from a vertex `r₁` of `G₁` visits each vertex `a`
-- of `G₁` with probability `visitProb G₁ r₁ a`, and each vertex `w ≠ r₂` of `G₂` with probability
-- `visitProb G₁ r₁ ℓ * visitProb G₂ r₂ w`.
theorem visitProb_graft (hG₁ : G₁.IsAcyclic) (hG₂ : G₂.IsAcyclic) (hℓ : ℓ ∈ G₁.leaves)
    (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (r₁ : V₁) :
    (∀ a, visitProb (graft G₁ ℓ G₂ r₂) (.inl r₁) (.inl a) = visitProb G₁ r₁ a) ∧
      ∀ w : {w : V₂ // w ≠ r₂}, visitProb (graft G₁ ℓ G₂ r₂) (.inl r₁) (.inr w) =
        visitProb G₁ r₁ ℓ * visitProb G₂ r₂ w.1 := by
  let x : V₁ ⊕ {w : V₂ // w ≠ r₂} → ℝ := fun y => match y with
    | .inl a => visitProb G₁ r₁ a
    | .inr w => visitProb G₁ r₁ ℓ * visitProb G₂ r₂ w.1
  have hx : ∀ y, x y = visitProb (graft G₁ ℓ G₂ r₂) (.inl r₁) y := by
    refine visitProb_unique_trans (graft_isAcyclic hG₁ hG₂ hr₂) x fun y => ?_
    rw [Fintype.sum_sum_type]
    rcases y with b | w
    · simp only [x, trans_graft_inl_inl hℓ hr₂, trans_graft_inr_inl hr₂, mul_zero,
        sum_const_zero, add_zero, Sum.inl.injEq]
      exact visitProb_eq_trans_rec hG₁ r₁ b
    · simp only [x, trans_graft_inl_inr hℓ hr₂, trans_graft_inr_inr hr₂, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true, reduceCtorEq, ite_false, zero_add]
      rw [visitProb_eq_trans_rec hG₂ r₂ w.1]
      simp only [w.2, ite_false, zero_add]
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun u => visitProb G₂ r₂ u * trans G₂ u w.1) r₂,
        visitProb_self hG₂ hr₂, mul_add, one_mul, mul_sum]
      simp only [mul_assoc]
  exact ⟨fun a => (hx (.inl a)).symm, fun w => (hx (.inr w)).symm⟩

/-- **Grafting property of the $B_2$ index.** Let $G_1$ and $G_2$ be directed graphs without
directed cycles on finite vertex sets $V_1$ and $V_2$, let $r_1 \in V_1$, let $\ell \in V_1$ be a
leaf of $G_1$ (a vertex without children) and let $r_2 \in V_2$ be a vertex with no parent in
$G_2$. Let $G$ be the graft that identifies $\ell$ with $r_2$: its vertices are those of $V_1$ and
those of $V_2$ other than $r_2$, and its arcs are the arcs of $G_1$ and the arcs of $G_2$ with
$r_2$ replaced by $\ell$. The index of $G$ is then given by

$$B_2(G) = B_2(G_1) + p_\ell \, B_2(G_2),$$

in which $B_2(G)$ and $B_2(G_1)$ are taken from $r_1$, $B_2(G_2)$ from $r_2$, and $p_\ell$ is the
probability that the walk on $G_1$ started at $r_1$ stops at $\ell$. Here, for a
directed graph $H$ on a finite set with $n$ vertices and a start vertex $s$,
$B_2(H) = -\sum_\ell p_\ell \log_2 p_\ell$ over the leaves $\ell$ of $H$ (a term with
$p_\ell = 0$ being $0$), where $p_v = \sum_{k=0}^{n-1} (Q^k)_{sv}$, $Q^0$ is the identity matrix,
$Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and $Q_{uw} = 0$ otherwise, and $d^+(u)$ is the number
of children of $u$; without directed cycles, $p_v$ is the probability that the walk from $s$,
moving at each step to a child chosen uniformly at random, visits $v$.

Source: [F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(Proposition 1.3, p. 4)][bienvenu2026galled], which states it for finite phylogenetic networks
$G_1$ and $G_2$, with the walks started at their roots. -/
theorem b2Index_graft (hG₁ : G₁.IsAcyclic) (hG₂ : G₂.IsAcyclic) (hℓ : ℓ ∈ G₁.leaves)
    (hr₂ : ∀ u, ¬ G₂.Adj u r₂) (r₁ : V₁) :
    b2Index (graft G₁ ℓ G₂ r₂) (.inl r₁) = b2Index G₁ r₁ + visitProb G₁ r₁ ℓ * b2Index G₂ r₂ := by
  obtain ⟨h₁, h₂⟩ := visitProb_graft hG₁ hG₂ hℓ hr₂ r₁
  simp only [b2Index_eq_sum_negMulLog]
  rw [mul_div_assoc', ← add_div]
  congr 1
  set p₁ := visitProb G₁ r₁ with hp₁
  set p₂ := visitProb G₂ r₂ with hp₂
  -- Split the leaves of the graft into those of `G₁` (with `ℓ` a leaf exactly when `r₂` is one)
  -- and those of `G₂` other than `r₂`.
  have hleaf_inl : ∀ a, a ≠ ℓ →
      (Sum.inl a ∈ (graft G₁ ℓ G₂ r₂).leaves ↔ a ∈ G₁.leaves) := by
    intro a ha
    rw [mem_leaves_iff_card, mem_leaves_iff_card, card_graft_inl_of_ne ha]
  have hleaf_ℓ : Sum.inl ℓ ∈ (graft G₁ ℓ G₂ r₂).leaves ↔ r₂ ∈ G₂.leaves := by
    rw [mem_leaves_iff_card, mem_leaves_iff_card, card_graft_inl_self hℓ hr₂]
  have hleaf_inr : ∀ u : {u : V₂ // u ≠ r₂},
      (Sum.inr u ∈ (graft G₁ ℓ G₂ r₂).leaves ↔ u.1 ∈ G₂.leaves) := by
    intro u
    rw [mem_leaves_iff_card, mem_leaves_iff_card, card_graft_inr hr₂]
  rw [← sum_ite_mem_eq (graft G₁ ℓ G₂ r₂).leaves, Fintype.sum_sum_type]
  simp only [h₁, h₂]
  have hA : ∑ a, (if Sum.inl a ∈ (graft G₁ ℓ G₂ r₂).leaves then negMulLog (p₁ a) else 0) =
      (if r₂ ∈ G₂.leaves then negMulLog (p₁ ℓ) else 0) +
        ∑ a ∈ univ.erase ℓ, (if a ∈ G₁.leaves then negMulLog (p₁ a) else 0) := by
    rw [← add_sum_erase _ _ (mem_univ ℓ)]
    simp only [hleaf_ℓ]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    simp only [hleaf_inl a (ne_of_mem_erase ha)]
  have hA' : ∑ a ∈ G₁.leaves, negMulLog (p₁ a) = negMulLog (p₁ ℓ) +
      ∑ a ∈ univ.erase ℓ, (if a ∈ G₁.leaves then negMulLog (p₁ a) else 0) := by
    rw [← sum_ite_mem_eq G₁.leaves, ← add_sum_erase _ _ (mem_univ ℓ)]
    simp [hℓ]
  have hsum₂ := sum_visitProb_leaves_eq_one hG₂ r₂
  have hroot₂ := visitProb_self hG₂ hr₂
  rw [← hp₂] at hsum₂ hroot₂
  have hB1 : ∑ u : {u : V₂ // u ≠ r₂}, (if u.1 ∈ G₂.leaves then p₂ u.1 else 0) =
      1 - (if r₂ ∈ G₂.leaves then 1 else 0) := by
    have h := hsum₂
    rw [← sum_ite_mem_eq G₂.leaves, Fintype.sum_eq_add_sum_subtype_ne _ r₂, hroot₂] at h
    linarith
  have hB2 : ∑ u : {u : V₂ // u ≠ r₂}, (if u.1 ∈ G₂.leaves then negMulLog (p₂ u.1) else 0) =
      ∑ w ∈ G₂.leaves, negMulLog (p₂ w) := by
    rw [← sum_ite_mem_eq G₂.leaves, Fintype.sum_eq_add_sum_subtype_ne _ r₂, hroot₂,
      negMulLog_one]
    simp
  have hB : ∑ u : {u : V₂ // u ≠ r₂},
      (if Sum.inr u ∈ (graft G₁ ℓ G₂ r₂).leaves then negMulLog (p₁ ℓ * p₂ u.1) else 0) =
      negMulLog (p₁ ℓ) * (1 - if r₂ ∈ G₂.leaves then 1 else 0) +
        p₁ ℓ * ∑ w ∈ G₂.leaves, negMulLog (p₂ w) := by
    rw [← hB1, ← hB2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [hleaf_inr u, negMulLog_mul]
    split_ifs <;> ring
  rw [hA, hA', hB]
  split_ifs <;> ring

end Graft

section RootJoin

/-- **Cherry.** The cherry is the directed graph with three vertices, a root $\rho$ and two leaves
$a$ and $b$, whose only arcs are $\rho \to a$ and $\rho \to b$ (in Lean, the vertex set is
`Option Bool`, with root `none` and leaves `some false` and `some true`).

Source: introduced here. -/
def cherry : Digraph (Option Bool) where
  Adj x y := x = none ∧ y ≠ none

instance instDecidableRelCherryAdj : DecidableRel cherry.Adj :=
  fun x y => inferInstanceAs (Decidable (x = none ∧ y ≠ none))

@[simp] lemma cherry_adj (x y : Option Bool) : cherry.Adj x y ↔ x = none ∧ y ≠ none := Iff.rfl

-- The cherry is a rooted tree with root `none`.
lemma cherry_isRootedTree : cherry.IsRootedTree none := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨by simp, fun v hv => ⟨none, by simpa using hv, fun u hu => ((cherry_adj u v).mp hu).1⟩,
    ?_⟩
  rintro (_ | b)
  · exact .refl
  · exact .single (by simp)

private lemma card_cherry_none : #{y | cherry.Adj none y} = 2 := by decide

-- The walk on the cherry started at its root stops at each leaf with probability `1 / 2`.
lemma visitProb_cherry (b : Bool) : visitProb cherry none (some b) = 1 / 2 := by
  let x : Option Bool → ℝ := fun y => match y with | none => 1 | some _ => 1 / 2
  have hx : ∀ y, x y = visitProb cherry none y := by
    refine visitProb_unique cherry_isRootedTree.1 x fun y => ?_
    rcases y with _ | b
    · simp [x]
    · simp only [Fintype.sum_option, x]
      rw [card_cherry_none]
      norm_num
  exact (hx (some b)).symm

-- The `B₂` index of the cherry, taken from its root, is `1`.
lemma b2Index_cherry : b2Index cherry none = 1 := by
  have hleaves : cherry.leaves = {some false, some true} := by decide
  rw [b2Index, hleaves, sum_pair (by decide), visitProb_cherry, visitProb_cherry, one_div,
    logb_inv, logb_self_eq_one one_lt_two]
  ring

variable {V₁ V₂ : Type*}

/-- **Root join of two digraphs.** Let $G_1$ be a directed graph on a vertex set $V_1$ with a
vertex $r_1$, and let $G_2$ be a directed graph on a vertex set $V_2$ with a vertex $r_2$. Their
root join is obtained from the cherry, a root $\rho$ with two leaf children $a$ and $b$, by
grafting $G_1$ at $a$ (identifying $a$ with $r_1$) and then $G_2$ at $b$ (identifying $b$ with
$r_2$). Its vertices are $\rho$, $a$, $b$, the vertices of $G_1$ other than $r_1$ and the vertices
of $G_2$ other than $r_2$; its arcs are $\rho \to a$, $\rho \to b$, the arcs of $G_1$ with $r_1$
replaced by $a$, and the arcs of $G_2$ with $r_2$ replaced by $b$.

Source: introduced here, for the galled trees of [F. Bienvenu, J.-J. Duchamps, M. Fuchs and
T.-C. Yu, *The $B_2$ index of galled trees* (§2, Figure 2, p. 6)][bienvenu2026galled] whose root
lies in no gall: there, the two children of the root are the roots of galled trees $G_1$ and
$G_2$. -/
def rootJoin (G₁ : Digraph V₁) (r₁ : V₁) (G₂ : Digraph V₂) (r₂ : V₂) :
    Digraph ((Option Bool ⊕ {w : V₁ // w ≠ r₁}) ⊕ {w : V₂ // w ≠ r₂}) :=
  graft (graft cherry (some false) G₁ r₁) (.inl (some true)) G₂ r₂

instance instDecidableRelRootJoinAdj (G₁ : Digraph V₁) [DecidableRel G₁.Adj] [DecidableEq V₁]
    (r₁ : V₁) (G₂ : Digraph V₂) [DecidableRel G₂.Adj] (r₂ : V₂) :
    DecidableRel (rootJoin G₁ r₁ G₂ r₂).Adj :=
  inferInstanceAs
    (DecidableRel (graft (graft cherry (some false) G₁ r₁) (.inl (some true)) G₂ r₂).Adj)

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : Digraph V₁}
  [DecidableRel G₁.Adj] {r₁ : V₁} {G₂ : Digraph V₂} [DecidableRel G₂.Adj] {r₂ : V₂}

/-- **$B_2$ index of a root with two subnetworks.** Let $G_1$ and $G_2$ be directed graphs without
directed cycles on finite vertex sets, with vertices $r_1$ of $G_1$ and $r_2$ of $G_2$ that have
no parent. Let $G$ be their root join: a new root $\rho$ whose two children are $r_1$ and $r_2$,
with $G_1$ and $G_2$ below them (the cherry with $G_1$ grafted at its first leaf and $G_2$ at its
second). Then

$$B_2(G) = \tfrac12 \big(B_2(G_1) + B_2(G_2)\big) + 1,$$

where $B_2(G)$ is taken from $\rho$, $B_2(G_1)$ from $r_1$ and $B_2(G_2)$ from $r_2$. Here, for a
directed graph $H$ on a finite set with $n$ vertices and a start vertex $s$,
$B_2(H) = -\sum_\ell p_\ell \log_2 p_\ell$ over the leaves $\ell$ of $H$ (its vertices without
children; a term with $p_\ell = 0$ is $0$), where $p_v = \sum_{k=0}^{n-1} (Q^k)_{sv}$, $Q^0$ is the
identity matrix, $Q_{uw} = 1/d^+(u)$ if $u \to w$ is an arc and $Q_{uw} = 0$ otherwise, and
$d^+(u)$ is the number of children of $u$.

Source: [F. Bienvenu, J.-J. Duchamps, M. Fuchs and T.-C. Yu, *The $B_2$ index of galled trees*
(§2, (3), p. 7)][bienvenu2026galled], which states it for a binary galled tree whose root lies in
no gall, $G_1$ and $G_2$ being its two subtrees, as a consequence of the grafting property. -/
theorem b2Index_rootJoin (hG₁ : G₁.IsAcyclic) (hG₂ : G₂.IsAcyclic) (hr₁ : ∀ u, ¬ G₁.Adj u r₁)
    (hr₂ : ∀ u, ¬ G₂.Adj u r₂) :
    b2Index (rootJoin G₁ r₁ G₂ r₂) (.inl (.inl none)) =
      (b2Index G₁ r₁ + b2Index G₂ r₂) / 2 + 1 := by
  have hcherry := cherry_isRootedTree.1
  have hleaf₁ : some false ∈ cherry.leaves := by decide
  have hleaf₂ : Sum.inl (some true) ∈ (graft cherry (some false) G₁ r₁).leaves := by
    rw [Digraph.mem_leaves]
    rintro (b | w) <;> simp
  change b2Index (graft (graft cherry (some false) G₁ r₁) (.inl (some true)) G₂ r₂)
    (.inl (.inl none)) = _
  rw [b2Index_graft (graft_isAcyclic hcherry hG₁ hr₁) hG₂ hleaf₂ hr₂,
    b2Index_graft hcherry hG₁ hleaf₁ hr₁, (visitProb_graft hcherry hG₁ hleaf₁ hr₁ none).1,
    visitProb_cherry, visitProb_cherry, b2Index_cherry]
  ring

end RootJoin

end Domains.Biology.Phylogenetics.B2Index
