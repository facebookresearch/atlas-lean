/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MarkovianBinaryTree
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Probabilities of Markovian binary trees solve their equations

For valid rates of a Markovian binary tree, `Domains.Biology.Phylogenetics.MarkovianBinaryTree`
defines the reconstructed tree process of the model and the probabilities $D^{(m)}_i(t)$ that the
process started from one tip of phase $i$ has exactly $m$ tips at time $t$ (for $m = 0$, the
extinction probabilities $E_i(t)$), and $D^{(n_L, m)}_i(t)$ that it has $m$ tips, $n_L$ of them in
the left subtree. This file states that these probabilities solve the extinction, lineage-count and
left-subtree equations on $[0, \infty)$, and that, for valid rates with $-D_0$ invertible and an
irreducible mean matrix $(-D_0)^{-1} \mathbf B(\mathbf 1 \oplus \mathbf 1)$ (`Rates.meanMatrix`),
Newton's iteration from $\mathbf 0$ converges to the least nonnegative zero of the right-hand side
of the extinction equation. That module proves uniqueness for the extinction equation for all rates
and existence for valid rates, uniqueness and existence for the lineage-count equations built on a
solution of the extinction equation, and uniqueness and existence for the left-subtree equations
built on a solution family of the lineage-count equations. For valid rates, it also proves that the
solutions of the extinction equation take values in $[0, 1]^n$, are nondecreasing and converge to
the least nonnegative zero of the right-hand side, which is the least nonnegative solution of the
fixed-point equation when $-D_0$ is invertible.

## References

* [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
  trees, and their reconciliation* (not read; unverified)][soewongsono2023matrix]
-/

public section

namespace WantedExt.Biology.Phylogenetics.MarkovianBinaryTreeWanted

open Domains.Biology.Phylogenetics.MarkovianBinaryTree
open Filter Topology

variable {n : ℕ}

/-- **Lineage-count probabilities of a Markovian binary tree solve their equations.** For valid
rates $D_0$, $\mathbf d$, $B$ (nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$,
conservative rows), let $D^{(m)}_i(t)$ be the probability that the reconstructed tree process
started from one tip of phase $i$ has exactly $m$ tips at time $t$. Then the extinction
probabilities $E_i(t) = D^{(0)}_i(t)$ satisfy $\mathbf E(0) = \mathbf 0$ and
$\mathbf E' = \mathbf d + D_0 \mathbf E + \mathbf B(\mathbf E \otimes \mathbf E)$ on $[0, \infty)$;
and for every $m \ge 1$, $\mathbf D^{(m)}(0)$ is the all-ones vector for $m = 1$ and $\mathbf 0$
otherwise, and on $[0, \infty)$

$$\mathbf D^{(m)\prime} = D_0 \mathbf D^{(m)} + \mathbf B(\mathbf D^{(0)} \otimes \mathbf D^{(m)} +
\mathbf D^{(m)} \otimes \mathbf D^{(0)}) +
\sum_{l=1}^{m-1} \mathbf B(\mathbf D^{(l)} \otimes \mathbf D^{(m-l)}).$$

Here $\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$, and derivatives at
$0$ are one-sided.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (8) and (9), p. 9; Lemma 1, (13), p. 10; (22) and Lemma 2,
(25), pp. 11–12) (not read; unverified)][soewongsono2023matrix]; the source states (9) citing an
earlier work. -/
public theorem_wanted isLineageSolution_lineageProb (M : Rates n) (hM : M.IsValid) :
    M.IsLineageSolution (fun m t i => M.lineageProb hM m t i)

/-- **Left-subtree probabilities of a Markovian binary tree solve their equations.** For valid rates
$D_0$, $\mathbf d$, $B$ (nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$, conservative
rows), $m \ge 2$ and $1 \le n_L \le m - 1$, let $D^{(l)}_i(t)$ be the probability that the
reconstructed tree process started from one tip of phase $i$ has exactly $l$ tips at time $t$, and
$D^{(n_L, m)}_i(t)$ the probability that it has exactly $m$ tips at time $t$, $n_L$ of them in its
left subtree: at the earliest speciation both of whose sides have extant descendants at time $t$,
the side of the branch that continues the speciating branch. Then
$\mathbf D^{(n_L, m)}(0) = \mathbf 0$ and, on $[0, \infty)$,

$$\mathbf D^{(n_L, m)\prime} = D_0 \mathbf D^{(n_L, m)} +
\mathbf B(\mathbf D^{(0)} \otimes \mathbf D^{(n_L, m)} +
\mathbf D^{(n_L, m)} \otimes \mathbf D^{(0)}) +
\mathbf B(\mathbf D^{(n_L)} \otimes \mathbf D^{(m - n_L)}),$$

where $\mathbf B(\mathbf x \otimes \mathbf y)_i = \sum_{j,k} B_{i,jk} x_k y_j$ and the derivative at
$0$ is one-sided.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, (24) and Lemma 2, (26), p. 12) (not read;
unverified)][soewongsono2023matrix], which states it for $n \ge 2$ lineages (the $m$ here). -/
public theorem_wanted isLeftSolution_leftLineageProb (M : Rates n) (hM : M.IsValid) {nL m : ℕ}
    (hm : 2 ≤ m) (hnL₁ : 1 ≤ nL) (hnL₂ : nL ≤ m - 1) :
    M.IsLeftSolution (fun k t i => M.lineageProb hM k t i) nL m
      (fun t i => M.leftLineageProb hM nL m t i)

/-- **Newton's method for the ultimate extinction vector of a Markovian binary tree.** For valid
rates $D_0$, $\mathbf d$, $B$ (nonnegative off-diagonal $(D_0)_{ij}$, $d_i$ and $B_{i,jk}$,
conservative rows) with $-D_0$ invertible and with an irreducible mean matrix
$(-D_0)^{-1} \mathbf B(\mathbf 1 \oplus \mathbf 1)$, where $\mathbf B(\mathbf 1 \oplus \mathbf 1)$
is the matrix with entries $\sum_j B_{i,jl} + \sum_k B_{i,lk}$, let $\mathbf q$ be the least
solution with nonnegative entries of
$\mathbf d + D_0 \mathbf x + \mathbf B(\mathbf x \otimes \mathbf x) = \mathbf 0$, where
$\mathbf B(\mathbf x \otimes \mathbf x)_i = \sum_{j,k} B_{i,jk} x_k x_j$. The Newton iterates
$\mathbf E_k$ from $\mathbf E_0 = \mathbf 0$, with the inverse of a singular matrix read as $0$, are
nondecreasing, satisfy $\mathbf E_k \le \mathbf q$ entry by entry, and converge to $\mathbf q$; and
the Jacobian matrix of the extinction field is invertible at every $\mathbf E_k$ that is not a
solution.

The mean matrix is irreducible when its entries are nonnegative and, for all phases $i$ and $l$
($l = i$ included), a chain of positive entries leads from $i$ to $l$; for one phase, when its entry
is positive.

Invertibility of $-D_0$ is assumed because (10) is written with $(-D_0)^{-1}$, and irreducibility of
the mean matrix so that the Jacobian is invertible at every iterate that is not a solution. The
irreducibility hypothesis excludes some models in which the conclusions hold, such as one phase
without speciation.

Source: [A. C. Soewongsono et al., *Matrix-analytic methods for the evolution of species trees, gene
trees, and their reconciliation* (§3, p. 9) (not read; unverified)][soewongsono2023matrix], which
states that (10) can be solved by Newton's method from $\mathbf E_0 = \mathbf 0$, with the iteration
(11), citing P. C. Guo and S. F. Xu, *The modified Newton–Shamanskii method for the solution of a
quadratic vector equation arising in Markovian binary trees*, Calcolo 52(3) (2015), 317–325 (not
read; unverified), and S. Hautphenne, G. Latouche and M.-A. Remiche, *Algorithmic approach to the
extinction probability of branching processes*, Methodology and Computing in Applied Probability
13(1) (2011), 171–192 (not read; unverified). The source does not state the hypothesis on the mean
matrix, the monotonicity of the iterates, their bound by $\mathbf q$ or the invertibility of the
Jacobian matrix. -/
public theorem_wanted tendsto_newtonIterate (M : Rates n) (hM : M.IsValid) (hD : IsUnit (-M.D₀))
    (hirr : M.meanMatrix.IsIrreducible) {q : Fin n → ℝ}
    (hq : IsLeast {x | 0 ≤ x ∧ M.extinctionField x = 0} q) :
    Monotone M.newtonIterate ∧ (∀ k, M.newtonIterate k ≤ q) ∧
      Tendsto M.newtonIterate atTop (𝓝 q) ∧
      ∀ k, M.extinctionField (M.newtonIterate k) ≠ 0 →
        IsUnit (M.extinctionJacobian (M.newtonIterate k))

end WantedExt.Biology.Phylogenetics.MarkovianBinaryTreeWanted
