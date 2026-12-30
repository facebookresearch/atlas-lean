/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spanning forests of labelled directed graphs

For rates `W` on a finite vertex type, `IsSpanningForest W A f` says that `f` is the parent map of
a spanning forest of the graph of positive rates rooted exactly at `A`, and `forestWeight W A f`
is its weight. `spanningForests W A` is the finite set of these forests, `forestRoot f i` the root
reached from `i`, `forestsTo W B A` the forests in which the vertices of `B` reach distinct roots,
and `forestSign A B h f` the sign of the bijection they induce between the increasing listings of
`A` and `B`. For one root `r`, the spanning forests are the in-trees of
`MathlibExt.Biology.Dynamics.SystemsBiology.IsInTree` along positive-rate edges
(`isSpanningForest_singleton_iff`), and for nonnegative rates their total weight is the tree weight
of the rate matrix (`treeWeight_rateMatrix_eq_sum_forestWeight`).
-/

public section

namespace Domains.Biology.Dynamics.LaplacianSpanningForests

open Finset

section Forests

variable {V : Type*}

/-- **Spanning forests of a labelled directed graph.** Let $W$ give each ordered pair of distinct
vertices $i \ne j$ a rate $W(i, j)$, the graph having an edge $i \to j$ with label $W(i, j)$
exactly when $W(i, j) > 0$; the values $W(i, i)$ are not used. A spanning forest contains every
vertex, has at most one outgoing edge at each vertex and no cycle when edge directions are
ignored, and its roots are the vertices without outgoing edge. A spanning forest whose roots are
exactly the vertices of a set $A$ is recorded by its parent map $f$, where $f(i)$ is the head of
the outgoing edge of a vertex $i \notin A$ and $f(a) = a$ for $a \in A$: the fixed points of $f$
are exactly the vertices of $A$, every vertex $i \notin A$ has the edge $i \to f(i)$, that is
$W(i, f(i)) > 0$, and from every vertex some iterate of $f$ reaches $A$, so that the forest has no
cycle. The definition does not require the graph to be connected.

This parent-map encoding of spanning forests is introduced here.

Source: as defined on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
def IsSpanningForest (W : V → V → ℝ) (A : Finset V) (f : V → V) : Prop :=
  (∀ i, f i = i ↔ i ∈ A) ∧ (∀ i ∉ A, 0 < W i (f i)) ∧ ∀ i, ∃ n, f^[n] i ∈ A

theorem isSpanningForest_iff (W : V → V → ℝ) (A : Finset V) (f : V → V) :
    IsSpanningForest W A f ↔
      (∀ i, f i = i ↔ i ∈ A) ∧ (∀ i ∉ A, 0 < W i (f i)) ∧ ∀ i, ∃ n, f^[n] i ∈ A := by
  rw [IsSpanningForest]

variable [Fintype V]

/-- **The root reached in a spanning forest.** For the parent map $f$ of a spanning forest $F$ on
$N$ vertices, the root $\chi_F(i)$ that the vertex $i$ leads to is $f^N(i)$, the vertex reached
from $i$ by following outgoing edges $N$ times: a path to a root has fewer than $N$ edges, and a
root has no outgoing edge.

This iterate form of the root map is introduced here.

Source: as defined on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
def forestRoot (f : V → V) (i : V) : V :=
  f^[Fintype.card V] i

theorem forestRoot_eq (f : V → V) (i : V) : forestRoot f i = f^[Fintype.card V] i := by
  rw [forestRoot]

variable [DecidableEq V]

/-- **The weight of a spanning forest.** The weight $w(F)$ of a spanning forest $F$ rooted at a
set $A$ of vertices, with parent map $f$, is the product $\prod_{i \notin A} W(i, f(i))$ of the
labels of its edges.

Source: as defined on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
noncomputable def forestWeight (W : V → V → ℝ) (A : Finset V) (f : V → V) : ℝ :=
  ∏ i ∈ Aᶜ, W i (f i)

/-- **Spanning forests rooted at a set of vertices.** $\Phi_A(G)$ is the finite set of the spanning
forests of the graph $G$ of positive rates whose roots are exactly the vertices of $A$, each
recorded by its parent map. The weight of a set of forests is the sum of their weights, so
$w(\Phi_A(G)) = \sum_{F \in \Phi_A(G)} w(F)$.

Source: as defined on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
noncomputable def spanningForests (W : V → V → ℝ) (A : Finset V) : Finset (V → V) := by
  classical
  exact univ.filter (IsSpanningForest W A)

/-- **Spanning forests in which given vertices reach distinct roots.** For sets $A$ and $B$ of
vertices, $\Phi_{B \to A}(G) \subseteq \Phi_A(G)$ consists of the spanning forests $F$ rooted at
$A$ in which the vertices of $B$ have paths to pairwise distinct roots, that is, in which the root
map $\chi_F$ is injective on $B$. The repository page uses it for $\#A = \#B$, and the definition
does not require it.

Source: as defined on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
noncomputable def forestsTo (W : V → V → ℝ) (B A : Finset V) : Finset (V → V) := by
  classical
  exact (spanningForests W A).filter fun f => Set.InjOn (forestRoot f) B

theorem forestWeight_eq (W : V → V → ℝ) (A : Finset V) (f : V → V) :
    forestWeight W A f = ∏ i ∈ Aᶜ, W i (f i) := by
  rw [forestWeight]

theorem mem_spanningForests {W : V → V → ℝ} {A : Finset V} {f : V → V} :
    f ∈ spanningForests W A ↔ IsSpanningForest W A f := by
  simp [spanningForests]

theorem mem_forestsTo {W : V → V → ℝ} {B A : Finset V} {f : V → V} :
    f ∈ forestsTo W B A ↔ f ∈ spanningForests W A ∧ Set.InjOn (forestRoot f) B := by
  simp [forestsTo]

end Forests

section Sign

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **The sign of a spanning forest relative to two vertex sets.** For sets $A$ and $B$ of $k$
vertices, listed increasingly as $a_1 < \dots < a_k$ and $b_1 < \dots < b_k$, let
$\eta : A \to B$ send $a_i$ to $b_i$. For a spanning forest $F \in \Phi_{B \to A}(G)$ the map
$\chi_F \circ \eta$ permutes $A$, and its sign $\operatorname{sgn}(\chi_F \circ \eta)$ is the
determinant of the $k \times k$ matrix whose entry in row $i$ and column $j$ is $1$ when
$\chi_F(b_i) = a_j$ and $0$ otherwise. When the vertices of $B$ do not reach distinct roots in
$A$, this matrix has a zero row or two equal rows, and the determinant is $0$.

This determinant form of the sign is introduced here.

Source: as defined on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
def forestSign (A B : Finset V) (h : B.card = A.card) (f : V → V) : ℤ :=
  (Matrix.of fun i j : Fin A.card =>
    if forestRoot f (B.orderEmbOfFin h i) = A.orderEmbOfFin rfl j then (1 : ℤ) else 0).det

theorem forestSign_eq (A B : Finset V) (h : B.card = A.card) (f : V → V) :
    forestSign A B h f =
      (Matrix.of fun i j : Fin A.card =>
        if forestRoot f (B.orderEmbOfFin h i) = A.orderEmbOfFin rfl j then (1 : ℤ) else 0).det := by
  rw [forestSign]

end Sign

section Trees

open MathlibExt.Biology.Dynamics.SystemsBiology WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

variable {V : Type*}

theorem isSpanningForest_singleton_iff (W : V → V → ℝ) (r : V) (f : V → V) :
    IsSpanningForest W {r} f ↔ IsInTree r f ∧ ∀ i, i ≠ r → 0 < W i (f i) := by
  simp only [isSpanningForest_iff, IsInTree, mem_singleton]
  constructor
  · rintro ⟨hfix, hW, hreach⟩
    exact ⟨⟨(hfix r).2 rfl, hreach⟩, hW⟩
  · rintro ⟨⟨hr, hreach⟩, hW⟩
    refine ⟨fun i => ⟨fun hi => ?_, fun hi => hi ▸ hr⟩, hW, hreach⟩
    obtain ⟨n, hn⟩ := hreach i
    rwa [Function.iterate_fixed hi] at hn

variable [Fintype V] [DecidableEq V]

theorem treeWeight_rateMatrix_eq_sum_forestWeight {W : V → V → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (r : V) :
    treeWeight (rateMatrix W) r = ∑ f ∈ spanningForests W {r}, forestWeight W {r} f := by
  classical
  have hcompl : ({r} : Finset V)ᶜ = univ.erase r := by
    ext i
    simp
  -- on an in-tree, every vertex other than `r` moves, so the rate matrix reads the rates
  have hprod : ∀ t, IsInTree r t →
      ∏ i ∈ univ.erase r, rateMatrix W i (t i) = forestWeight W {r} t := by
    intro t ht
    rw [forestWeight_eq, hcompl]
    refine prod_congr rfl fun i hi => ?_
    have hne : i ≠ t i := by
      intro h
      obtain ⟨n, hn⟩ := ht.2 i
      rw [Function.iterate_fixed h.symm] at hn
      exact (ne_of_mem_erase hi) hn
    simp [rateMatrix, hne]
  rw [treeWeight]
  rw [sum_congr rfl fun t ht => hprod t (mem_filter.1 ht).2]
  rw [← sum_filter_add_sum_filter_not (univ.filter (IsInTree r))
    (fun t => ∀ i, i ≠ r → 0 < W i (t i))]
  have hzero : ∑ t ∈ (univ.filter (IsInTree r)).filter (fun t => ¬ ∀ i, i ≠ r → 0 < W i (t i)),
      forestWeight W {r} t = 0 := by
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨i, hir, hi⟩ := not_forall₂.1 (fun h => (mem_filter.1 ht).2 fun i hi => h i hi)
    rw [forestWeight_eq]
    refine prod_eq_zero (i := i) (by simpa using hir) ?_
    exact le_antisymm (not_lt.1 hi) (hW i (t i))
  rw [hzero, add_zero]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp [mem_spanningForests, isSpanningForest_singleton_iff]

end Trees

end Domains.Biology.Dynamics.LaplacianSpanningForests
