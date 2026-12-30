/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LaplacianSpanningForests
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Spanning-forest formulas for Laplacian submatrices

Target statements for the Laplacian of a linear-framework graph with rates `W` on `Fin N`: the
All-Minors Matrix-Tree theorem (`det_laplacian_submatrix_eq`); Proposition 2, that the submatrix
deleting the rows and the columns of a nonempty proper vertex set `A` is invertible exactly when a
spanning forest rooted at `A` exists (`isUnit_laplacian_submatrix_iff`), and that the entries of its
inverse are then ratios of forest weights (`inv_laplacian_submatrix_apply`); the terminal-component
criterion for the nonvanishing of the weight of the spanning forests rooted at a vertex set
(`sum_forestWeight_ne_zero_iff`); and the bound of the number of terminal components by the number
of roots of a spanning forest (`card_isTerminal_le_card`).
-/

public section

namespace WantedExt.Biology.LaplacianSpanningForestsWanted

open Finset Domains.Biology.Dynamics.LaplacianSpanningForests
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted (laplacian IsTerminal)

/-- **All-Minors Matrix-Tree theorem for Laplacians of linear-framework graphs.** The repository
page states that, for a linear-framework graph $G$ (a finite, simple, directed graph on the
vertices $1, \dots, N$ with positive edge labels $\ell(i \to j)$, connected when edge directions
are ignored) and proper nonempty vertex sets $A, B \subsetneq V(G)$ with $\#A = \#B = k$, listed
increasingly as $a_1 < \dots < a_k$ and $b_1 < \dots < b_k$, with $\eta(a_i) = b_i$,

$$
\det L(G)[\bar B, \bar A] = (-1)^{N - k + \sum_{a \in A} a + \sum_{b \in B} b}
\sum_{F \in \Phi_{B \to A}(G)} \operatorname{sgn}(\chi_F \circ \eta)\, w(F),
$$

where $L(G)[\bar B, \bar A]$ deletes the rows in $B$ and the columns in $A$ of the Laplacian
$L(G)$, $\Phi_{B \to A}(G)$ is the set of spanning forests rooted exactly at $A$ in which each
vertex of $B$ has a path to a distinct root, $w(F)$ is the product of the edge labels of $F$, and
$\chi_F : B \to A$ sends each $b$ to the root it leads to in $F$.

Conventions: the vertices are $0, \dots, N - 1$, the vertex $v$ being the vertex $v + 1$ of the
page; $W \ge 0$ and $\ell(i \to j) = W(i, j)$ when $W(i, j) > 0$; $L(G)_{ij} = W(j, i)$ for
$i \ne j$ and $L(G)_{jj} = -\sum_{k \ne j} W(j, k)$; the order embeddings $\beta$ and $\alpha$ list
$\bar B$ and $\bar A$ increasingly; spanning forests are parent maps.

Source: as stated on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem,
Eq. 7))][nam2025algebraic] (not read; unverified). -/
theorem_wanted det_laplacian_submatrix_eq {N : ℕ} (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b ∨ 0 < W b a) i j)
    {k : ℕ} (A B : Finset (Fin N)) (hA : A.card = k) (hB : B.card = k) (hk : 0 < k) (hkN : k < N)
    (α β : Fin (N - k) ↪o Fin N) (hα : Set.range α = ↑Aᶜ) (hβ : Set.range β = ↑Bᶜ) :
    ((laplacian W).submatrix β α).det =
      (-1) ^ (N - k + ∑ a ∈ A, ((a : ℕ) + 1) + ∑ b ∈ B, ((b : ℕ) + 1)) *
        ∑ F ∈ forestsTo W B A, (forestSign A B (hB.trans hA.symm) F : ℝ) * forestWeight W A F

/-- **A Laplacian principal submatrix is invertible exactly when a spanning forest exists.** The
repository page states that, for a linear-framework graph $G$ (a finite, simple, directed graph on
the vertices $1, \dots, N$ with positive edge labels $\ell(i \to j)$, connected when edge
directions are ignored) and a vertex set $\emptyset \ne A \subsetneq V(G)$ with $\#A = k$, the
matrix $L(G)[\bar A, \bar A]$ obtained from the Laplacian $L(G)$ by deleting the rows and the
columns in $A$ is invertible if and only if $\Phi_A(G) \ne \emptyset$, that is, if and only if $G$
has a spanning forest whose roots are exactly the vertices of $A$.

Conventions: the vertices are $0, \dots, N - 1$; $W \ge 0$ and $\ell(i \to j) = W(i, j)$ when
$W(i, j) > 0$; $L(G)_{ij} = W(j, i)$ for $i \ne j$ and $L(G)_{jj} = -\sum_{k \ne j} W(j, k)$; the
order embedding $\theta$ lists $\bar A$ increasingly; spanning forests are parent maps.

Source: as stated on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Proposition 2)][nam2025algebraic] (not read; unverified). -/
theorem_wanted isUnit_laplacian_submatrix_iff {N : ℕ} (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b ∨ 0 < W b a) i j)
    {k : ℕ} (A : Finset (Fin N)) (hA : A.card = k) (hk : 0 < k) (hkN : k < N)
    (θ : Fin (N - k) ↪o Fin N) (hθ : Set.range θ = ↑Aᶜ) :
    IsUnit ((laplacian W).submatrix θ θ) ↔ (spanningForests W A).Nonempty

/-- **Entries of the inverse of a Laplacian principal submatrix as spanning-forest ratios.** The
repository page states that, for a linear-framework graph $G$ (a finite, simple, directed graph on
the vertices $1, \dots, N$ with positive edge labels $\ell(i \to j)$, connected when edge
directions are ignored) and a vertex set $\emptyset \ne A \subsetneq V(G)$ with $\#A = k$ and
$\Phi_A(G) \ne \emptyset$, where $\theta_{\bar A}$ lists $\bar A$ increasingly, for
$i, j \in \{1, \dots, N - k\}$

$$
\big(L(G)[\bar A, \bar A]^{-1}\big)_{ij} = -\,\frac{w\big(\Phi_{A \cup \{\theta_{\bar A}(j)\} \to
A \cup \{\theta_{\bar A}(i)\}}(G)\big)}{w\big(\Phi_A(G)\big)},
$$

where $L(G)[\bar A, \bar A]$ deletes the rows and the columns in $A$ of the Laplacian $L(G)$,
$\Phi_A(G)$ is the set of spanning forests rooted exactly at $A$, $\Phi_{B \to A'}(G)$ the set of
those rooted exactly at $A'$ in which each vertex of $B$ has a path to a distinct root, and the
weight of a set of forests is the sum over its forests of the products of their edge labels.

Conventions: the vertices are $0, \dots, N - 1$ and the indices $i, j$ run over
$0, \dots, N - k - 1$; $W \ge 0$ and $\ell(i \to j) = W(i, j)$ when $W(i, j) > 0$;
$L(G)_{ij} = W(j, i)$ for $i \ne j$ and $L(G)_{jj} = -\sum_{k \ne j} W(j, k)$; the order embedding
$\theta$ is $\theta_{\bar A}$; spanning forests are parent maps.

Source: as stated on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Proposition 2)][nam2025algebraic] (not read; unverified). -/
theorem_wanted inv_laplacian_submatrix_apply {N : ℕ} (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b ∨ 0 < W b a) i j)
    {k : ℕ} (A : Finset (Fin N)) (hA : A.card = k) (hk : 0 < k) (hkN : k < N)
    (θ : Fin (N - k) ↪o Fin N) (hθ : Set.range θ = ↑Aᶜ) (hΦ : (spanningForests W A).Nonempty)
    (i j : Fin (N - k)) :
    ((laplacian W).submatrix θ θ)⁻¹ i j =
      -((∑ F ∈ forestsTo W (insert (θ j) A) (insert (θ i) A), forestWeight W (insert (θ i) A) F) /
        ∑ F ∈ spanningForests W A, forestWeight W A F)

/-- **Nonzero spanning-forest weight exactly when every terminal component meets the roots.** The
repository page states that, for a linear-framework graph $G$ (a finite, simple, directed graph
with positive edge labels, connected when edge directions are ignored) and a vertex set
$\emptyset \ne A \subsetneq V(G)$, the weight $w(\Phi_A(G))$ of the set of spanning forests rooted
exactly at $A$, the sum over these forests of the products of their edge labels, is nonzero
precisely when every terminal strongly connected component of $G$ meets $A$.

Conventions: the vertices are $0, \dots, N - 1$; $W \ge 0$ and $\ell(i \to j) = W(i, j)$ when
$W(i, j) > 0$; a terminal strongly connected component is a nonempty maximal set of mutually
reachable vertices that no edge leaves; spanning forests are parent maps.

Source: as stated on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
theorem_wanted sum_forestWeight_ne_zero_iff {N : ℕ} (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b ∨ 0 < W b a) i j)
    (A : Finset (Fin N)) (hA : A.Nonempty) (hA' : A ≠ univ) :
    ∑ F ∈ spanningForests W A, forestWeight W A F ≠ 0 ↔
      ∀ C : Set (Fin N), IsTerminal W C → ∃ a ∈ A, a ∈ C

/-- **A spanning forest has at least as many roots as there are terminal components.** The
repository page states that the number of roots of any spanning forest of a linear-framework graph
$G$ (a finite, simple, directed graph with positive edge labels, connected when edge directions are
ignored) is at least the number of terminal strongly connected components of $G$.

Conventions: the vertices are $0, \dots, N - 1$; $W \ge 0$ and $\ell(i \to j) = W(i, j)$ when
$W(i, j) > 0$; a spanning forest is a parent map and $A$ its set of roots; a terminal strongly
connected component is a nonempty maximal set of mutually reachable vertices that no edge leaves.

Source: as stated on the repository page
[Spanning-forest formula for inverses of Laplacian submatrices](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/spanning-forest-formula-for-inverses-of-laplacian-submatrices.md),
which credits [K.-M. Nam, J. Gunawardena, *Algebraic formulas for first-passage times of Markov
processes in the linear framework* (Theorem 1 (All-Minors Matrix-Tree theorem, Eq. 7),
Proposition 2, Lemma 3 and Eq. (24))][nam2025algebraic] (not read; unverified). -/
theorem_wanted card_isTerminal_le_card {N : ℕ} (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b ∨ 0 < W b a) i j)
    (A : Finset (Fin N)) {F : Fin N → Fin N} (hF : F ∈ spanningForests W A) :
    Nat.card {C : Set (Fin N) // IsTerminal W C} ≤ A.card

end WantedExt.Biology.LaplacianSpanningForestsWanted
