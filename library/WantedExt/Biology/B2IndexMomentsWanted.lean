/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.B2BalanceIndex
public import Domains.Biology.Phylogenetics.B2Index
public import WantedExt.Biology.QuadraticCollessIndexWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Moments and extremal values of the Shao–Sokal $B_2$ index

The $B_2$ index of Shao and Sokal measures the balance of a finite rooted phylogeny by the Shannon
entropy, in bits, of the leaf at which the simple forward random walk from the root ends.
Bienvenu, Cardona and Scornavacca bound it by $0$ and $\log_2 n$ on finite rooted phylogenies with
$n$ leaves, and give recursions for its mean and variance under Markov branching laws, its mean and
the limit of its variance under the Yule (equal-rate Markov) and uniform models, its mean on
Galton–Watson trees cut after $k$ generations and its variance on critical binary ones, and its
least and greatest values on the rooted binary trees with $n$ leaves. This file states these
results, for the index of finite directed graphs of `Domains.Biology.Phylogenetics.B2Index` and the
index and the random trees of `Domains.Biology.Phylogenetics.B2BalanceIndex`.

## Main statement

* `b2Index_moments_and_extremal_values`: the bounds $0 \le B_2 \le \log_2 n$ on finite rooted
  phylogenies, the depth formula on binary trees, the root-join identity, the recursions for the
  mean and variance under Markov branching laws, the Yule and uniform means and variance limits,
  the Galton–Watson mean, the critical binary Galton–Watson variances, and the extremal values on
  binary trees.

## Implementation notes

* Finite rooted phylogenies are finite directed graphs `G : Digraph V` with no directed cycle in
  which a vertex `r` is the only vertex without incoming edges (`G.roots = {r}`); their leaves are
  `G.leaves`, and their index is `Domains.Biology.Phylogenetics.B2Index.b2Index G r`. The other
  clauses are stated for the trees `RTree`, their index `b2Index` and the index `binaryB2Index` of
  rooted binary phylogenetic trees.
* In the Markov branching clauses, $q_n$ is a law on $\{1, \dots, n - 1\}$ for $n \ge 2$.
* The Galton–Watson mean is stated in $[0, \infty]$, so it covers every offspring law, including
  those with $\mathbb E[\log_2(Y_t) \mathbf 1_{Y_t > 0}] = \infty$.
* The uniform model is the uniform law on the rooted binary phylogenetic trees on the labels
  $1, \dots, n$, of which there are $(2n - 3)!!$ (`nat_card_rootedBinaryTree`).

## References

* [F. Bienvenu, G. Cardona and C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of
  phylogenetic balance*][bienvenu2021revisiting]
-/

public section

namespace WantedExt.Biology.B2IndexMomentsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount WantedExt.Biology.QuadraticCollessIndexWanted
open Domains.Biology.Phylogenetics.CollessLikeIndices Domains.Biology.Phylogenetics.B2BalanceIndex
open Filter
open scoped ENNReal Topology

/-- **Moments and extremal values of the $B_2$ balance index** (Bienvenu, Cardona and
Scornavacca). A finite rooted phylogeny is a finite directed graph with no directed cycle in which
exactly one vertex, the root, has no incoming edge; its leaves are its vertices with no outgoing
edge. For a vertex $u$ let $d^+(u)$ be its number of children, the vertices $w$ with an edge
$u \to w$, let $Q$ be the matrix indexed by the vertices with $Q_{uw} = 1/d^+(u)$ if $u \to w$ is
an edge and $Q_{uw} = 0$ otherwise, and for a leaf $\ell$ let
$p_\ell = \sum_{k=0}^{m-1} (Q^k)_{\rho \ell}$, where $m$ is the number of vertices, $\rho$ is the
root and $Q^0$ is the identity matrix; $p_\ell$ is read as the probability that the simple forward
random walk started at the root, which moves to a child of its current vertex chosen uniformly at
random, ends at $\ell$. Let $B_2 = -\sum_\ell p_\ell \log_2 p_\ell$, the sum over the leaves. For
a finite rooted tree $T$ in which the children of each vertex are listed in order, a leaf being a
vertex with no children, $p_\ell$ is the probability that the walk from the root, which moves to a
child of its current vertex chosen uniformly at random, stops at the leaf $\ell$, and $B_2(T)$ is
given by the same formula. A rooted binary phylogenetic tree is read on any of its drawings in the
plane, and the depth $\delta_\ell$ of a leaf $\ell$ is the number of edges from the root to
$\ell$.

* *Bounds.* Every finite rooted phylogeny $N$ with $n$ leaves has $0 \le B_2(N) \le \log_2 n$.
* *Binary trees.* In a planar rooted binary tree $T$, $p_\ell = 2^{-\delta_\ell}$ for every leaf
  $\ell$, and $B_2(T) = \sum_\ell \delta_\ell 2^{-\delta_\ell}$.
* *Root join.* For finite rooted trees $T'$ and $T''$, the tree whose root has exactly the two
  subtrees $T'$ and $T''$ has $B_2 = \frac12 (B_2(T') + B_2(T'')) + 1$.
* *Markov branching trees.* Let $q = (q_n)_{n \ge 0}$ be laws on $\mathbb N$ such that, for every
  $n \ge 2$, $q_n$ is carried by $\{1, \dots, n - 1\}$ and $q_n(k) = q_n(n - k)$ for
  $1 \le k \le n - 1$. Let $T_n$ be the Markov branching tree with $n$ leaves and root-split laws
  $q$: the one-leaf tree for $n \le 1$, and for $n \ge 2$ a new root joined to two subtrees that,
  given $K_n$, are independent copies of $T_{K_n}$ and $T_{n - K_n}$, where $K_n$ has law $q_n$.
  Let $\mu_n$ and $v_n$ be the mean and the variance of $B_2(T_n)$. Then $\mu_1 = v_1 = 0$ and,
  for every $n \ge 2$, $\mu_n = \mathbb E[\mu_{K_n}] + 1$ and
  $v_n = \frac14 \operatorname{Var}(\mu_{K_n} + \mu_{n - K_n}) + \frac12 \mathbb E[v_{K_n}]$.
* *Yule model.* For root-split laws with $q_n(k) = 1/(n - 1)$ whenever $n \ge 2$ and
  $1 \le k \le n - 1$ (the equal-rate Markov model), with $\mu_n$ and $v_n$ as above,
  $\mu_n = \sum_{k=1}^{n-1} 1/k$ for every $n \ge 1$, and $v_n \to 2 - \pi^2/6$ as $n \to \infty$.
* *Uniform model.* For $T_n$ uniform on the rooted binary phylogenetic trees whose leaves are
  labelled bijectively by $1, \dots, n$, $\mathbb E[B_2(T_n)] = 3(n - 1)/(n + 1)$ for every
  $n \ge 1$, and $\operatorname{Var} B_2(T_n) \to 4/9$ as $n \to \infty$.
* *Galton–Watson trees.* Let $Y = (Y_t)_{t \ge 0}$ be laws on $\mathbb N$, and let $T_{\le k}$ be
  the tree formed by the generations $0, \dots, k$ of the Galton–Watson tree in which each
  individual of generation $t$ has, independently, a number of children of law $Y_t$. Let
  $\alpha_t = \mathbb P(Y_t > 0)$ and $\eta_t = \mathbb E[\log_2(Y_t) \mathbf 1_{Y_t > 0}]$. Then
  every $k \ge 0$ has
  $\mathbb E[B_2(T_{\le k})] = \sum_{t=0}^{k-1} \eta_t \prod_{s=0}^{t-1} \alpha_s$, with the
  expectations, sums and products taken in $[0, \infty]$, where $0 \cdot \infty = 0$.
* *Critical binary trees.* If every $Y_t$ is a law $\nu$ with $\nu(0) = \nu(2) = 1/2$, then
  $\operatorname{Var} B_2(T_{\le k}) = \frac43 - 2^{-k+2} + 4^{-k} (k + \frac83)$ for every
  $k \ge 0$, and the untruncated tree $T$, whose law gives each finite rooted tree $T'$ the
  probability $\prod_v \nu(c(v))$, where $v$ runs over the vertices of $T'$ and $c(v)$ is the
  number of children of $v$, has $\operatorname{Var} B_2(T) = 4/3$.
* *Extremal values.* Let $n \ge 1$, $m = \lfloor \log_2 n \rfloor$, $L_n = 2 - 2^{-n+2}$ and
  $U_n = m + (n - 2^m)/2^m$. Every rooted binary phylogenetic tree $T$ whose leaves are labelled
  bijectively by $1, \dots, n$ has $L_n \le B_2(T) \le U_n$. It has $B_2(T) = L_n$ exactly when
  it is a caterpillar, that is, has a drawing that is a single leaf or whose root has a single leaf
  as one subtree and a caterpillar as the other, and $B_2(T) = U_n$ exactly when it has a drawing
  whose leaf depths differ pairwise by at most one. Trees of both kinds exist.

Source: [F. Bienvenu, G. Cardona and C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of
phylogenetic balance* (Definitions 1.1 and 1.2, p. 3; Propositions 1.7 and 1.8, p. 4;
Corollary 1.12, p. 5; Theorem 2.3, p. 9; Theorem 3.1, p. 16; Proposition 3.3 and §3.2, p. 17;
Theorem 3.4, p. 18; Definition 3.6 and Theorem 3.7, p. 19; Theorem 3.9,
p. 21)][bienvenu2021revisiting], which states the root-join identity for rooted phylogenies and the
uniform model also as the PDA model. That the probabilities $\prod_v \nu(c(v))$ of the finite trees
sum to $1$ is derived here, where the critical binary Galton–Watson law is defined. -/
public theorem_wanted b2Index_moments_and_extremal_values :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (r : V),
      G.IsAcyclic → G.roots = {r} →
        0 ≤ Domains.Biology.Phylogenetics.B2Index.b2Index G r ∧
          Domains.Biology.Phylogenetics.B2Index.b2Index G r ≤ Real.logb 2 G.leaves.card) ∧
    (∀ {α : Type} (t : PlaneTree α),
      exitProbs (ofPlaneTree t) = (leafDepths (ofPlaneTree t)).map (fun d : ℕ => (1 / 2 : ℝ) ^ d) ∧
        b2Index (ofPlaneTree t) =
          ((leafDepths (ofPlaneTree t)).map (fun d : ℕ => (d : ℝ) * (1 / 2 : ℝ) ^ d)).sum) ∧
    (∀ t₁ t₂ : RTree, b2Index (.node [t₁, t₂]) = (b2Index t₁ + b2Index t₂) / 2 + 1) ∧
    (let μ : (ℕ → PMF ℕ) → ℕ → ℝ := fun q n =>
        ∑' t, (markovBranching q n t).toReal * b2Index (ofPlaneTree t)
      let v : (ℕ → PMF ℕ) → ℕ → ℝ := fun q n =>
        ∑' t, (markovBranching q n t).toReal * (b2Index (ofPlaneTree t) - μ q n) ^ 2
      (∀ q : ℕ → PMF ℕ,
        (∀ n, 2 ≤ n → ∀ k, q n k ≠ 0 → k ∈ Finset.Icc 1 (n - 1)) →
        (∀ n, 2 ≤ n → ∀ k ∈ Finset.Icc 1 (n - 1), q n k = q n (n - k)) →
        μ q 1 = 0 ∧ v q 1 = 0 ∧
          ∀ n, 2 ≤ n →
            let m := ∑ k ∈ Finset.Icc 1 (n - 1), (q n k).toReal * (μ q k + μ q (n - k))
            μ q n = ∑ k ∈ Finset.Icc 1 (n - 1), (q n k).toReal * μ q k + 1 ∧
              v q n =
                1 / 4 * ∑ k ∈ Finset.Icc 1 (n - 1),
                    (q n k).toReal * (μ q k + μ q (n - k) - m) ^ 2 +
                  1 / 2 * ∑ k ∈ Finset.Icc 1 (n - 1), (q n k).toReal * v q k) ∧
      ∀ q : ℕ → PMF ℕ,
        (∀ n, 2 ≤ n → ∀ k ∈ Finset.Icc 1 (n - 1), q n k = ((n - 1 : ℕ) : ℝ≥0∞)⁻¹) →
        (∀ n, 1 ≤ n → μ q n = ∑ k ∈ Finset.Icc 1 (n - 1), 1 / (k : ℝ)) ∧
          Tendsto (v q) atTop (𝓝 (2 - Real.pi ^ 2 / 6))) ∧
    (let N : ℕ → ℝ := fun n => Nat.card (RootedBinaryTree (Finset.Icc 1 n))
      let mean : ℕ → ℝ := fun n =>
        (∑' T : RootedBinaryTree (Finset.Icc 1 n), binaryB2Index T) / N n
      (∀ n, 1 ≤ n → mean n = 3 * ((n : ℝ) - 1) / ((n : ℝ) + 1)) ∧
        Tendsto (fun n => (∑' T : RootedBinaryTree (Finset.Icc 1 n),
          (binaryB2Index T - mean n) ^ 2) / N n) atTop (𝓝 (4 / 9))) ∧
    (∀ (Y : ℕ → PMF ℕ) (k : ℕ),
      let α : ℕ → ℝ≥0∞ := fun i => ∑' y : ℕ, if 0 < y then Y i y else 0
      let η : ℕ → ℝ≥0∞ := fun i =>
        ∑' y : ℕ, if 0 < y then Y i y * ENNReal.ofReal (Real.logb 2 y) else 0
      ∑' t, galtonWatson Y k t * ENNReal.ofReal (b2Index t) =
        ∑ i ∈ Finset.range k, η i * ∏ j ∈ Finset.range i, α j) ∧
    (∀ (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹),
      (∀ k : ℕ,
        let m := ∑' t, (galtonWatson (fun _ => ν) k t).toReal * b2Index t
        ∑' t, (galtonWatson (fun _ => ν) k t).toReal * (b2Index t - m) ^ 2 =
          4 / 3 - (2 : ℝ) ^ (-(k : ℤ) + 2) + (4 : ℝ) ^ (-(k : ℤ)) * (k + 8 / 3)) ∧
      (let L := criticalGaltonWatson ν h0 h2
        let m := ∑' t, (L t).toReal * b2Index t
        ∑' t, (L t).toReal * (b2Index t - m) ^ 2 = 4 / 3)) ∧
    ∀ n : ℕ, 1 ≤ n →
      let lower : ℝ := 2 - (2 : ℝ) ^ (-(n : ℤ) + 2)
      let upper : ℝ := Nat.log 2 n + ((n : ℝ) - 2 ^ Nat.log 2 n) / 2 ^ Nat.log 2 n
      let caterpillar : RootedBinaryTree (Finset.Icc 1 n) → Prop := fun T =>
        ∃ s : PlaneTree.On (Finset.Icc 1 n), (⟦s⟧ : RootedBinaryTree (Finset.Icc 1 n)) = T ∧
          IsCaterpillar s.val
      let levelled : RootedBinaryTree (Finset.Icc 1 n) → Prop := fun T =>
        ∃ s : PlaneTree.On (Finset.Icc 1 n), (⟦s⟧ : RootedBinaryTree (Finset.Icc 1 n)) = T ∧
          ∀ a ∈ leafDepths (ofPlaneTree s.val), ∀ b ∈ leafDepths (ofPlaneTree s.val), a ≤ b + 1
      (∃ T, caterpillar T) ∧ (∃ T, levelled T) ∧
        ∀ T, lower ≤ binaryB2Index T ∧ binaryB2Index T ≤ upper ∧
          (binaryB2Index T = lower ↔ caterpillar T) ∧ (binaryB2Index T = upper ↔ levelled T)

end WantedExt.Biology.B2IndexMomentsWanted
