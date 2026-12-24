/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.HaarLikeWavelets
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

/-!
# Haar-like sparsification of the covariance matrices of random k-regular trees

For `k ≥ 2` and `N ≥ 1`, a uniformly random `k`-regular planted tree with `N` internal vertices
(the root included) is a uniformly random element of the finite set
`regularShapeFinset k N` of tree shapes, a shape being a planted tree all of whose labels are
`()`. The children of a vertex stay ordered, so shapes are plane trees: two shapes that differ
only in the order of the children of a vertex are distinct. Svihla and Lladser give the leading
asymptotics of the mean and the variance of the internal path length of such a tree, and deduce
that, for positive edge lengths, with probability tending to one most entries of `Φᵀ C Φ`
vanish, where `C` is the phylogenetic covariance matrix of the tree and `Φ` its Haar-like
matrix, whose columns are its Haar-like wavelets. The deterministic results that they rest on are
proved in `Domains.Biology.Phylogenetics.HaarLikeWavelets`: the covariance matrix `C` maps a
wavelet `ψ` at the internal vertex `v` to the function `i ↦ ℓ*(i, v) ψ(i)`, a multiplier that
depends on both the leaf `i` and `v`, and the fraction of nonzero entries of `Φᵀ C Φ` is bounded
in terms of the internal path length.

## References

* S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of k-Regular
  Trees*, arXiv:2405.17847v1 (2024), <https://arxiv.org/abs/2405.17847v1>.
-/

namespace WantedExt.Biology.Phylogenetics.HaarLikeWaveletsWanted

open Filter Finset Topology Asymptotics Real
open scoped BigOperators
open Domains.Biology.Phylogenetics.LastOneOutGenes
open Domains.Biology.Phylogenetics.HaarLikeWavelets

/-- **Internal path length of a uniformly random k-regular tree.** Let $k \ge 2$. A planted tree has
a root $\circ$ joined by a single edge to the rest of the tree, every other vertex being a leaf or
having an ordered list of children; it is $k$-regular when every vertex other than $\circ$ that is
not a leaf has exactly $k$ children. Its internal vertices are $\circ$ and the vertices that are not
leaves, and its internal path length $\mathrm{IPL}(T)$ is the sum over the internal vertices $v$ of
the number of edges between $v$ and $\circ$. A shape is such a tree without edge lengths, its
children still ordered (a plane tree): two shapes that differ only in the order of the children of a
vertex are distinct. For $N \ge 1$, let $T$ be uniformly distributed on the finite set of the shapes
of $k$-regular planted trees with $N$ internal vertices. Then, as $N \to \infty$,

$$\mathbb E[\mathrm{IPL}(T)] = \sqrt{\frac{\pi k N^3}{2(k-1)}}\,\bigl(1 + O(N^{-1/2})\bigr),
\qquad \mathbb V[\mathrm{IPL}(T)] = \frac{k}{2(k-1)}\Bigl(\frac{10}{3} - \pi\Bigr) N^3
\bigl(1 + O(N^{-1/2})\bigr),$$

where $\mathbb E$ and $\mathbb V$ are the mean and the variance under the uniform distribution.

The source does not prove the variance formula in full, nor either formula for $k = 2$: its proof of
Theorem 3.2 gives only a sketch for the variance, and it assumes $k \ge 3$, referring the case
$k = 2$ to an earlier work (p. 11).

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Theorem 3.2, p. 11; Section 1.1, pp. 2–3. -/
theorem_wanted internalPathLength_uniform_asymptotics (k : ℕ) (hk : 2 ≤ k) :
    (∃ g : ℕ → ℝ, g =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      ∀ᶠ N : ℕ in atTop, 𝔼 T ∈ regularShapeFinset k N, (internalPathLength T : ℝ) =
        √(π * k * N ^ 3 / (2 * (k - 1))) * (1 + g N)) ∧
    ∃ g : ℕ → ℝ, g =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      ∀ᶠ N : ℕ in atTop, 𝔼 T ∈ regularShapeFinset k N, ((internalPathLength T : ℝ) -
          𝔼 T' ∈ regularShapeFinset k N, (internalPathLength T' : ℝ)) ^ 2 =
        k / (2 * (k - 1)) * (10 / 3 - π) * N ^ 3 * (1 + g N)

open scoped Classical in
/-- **Random k-regular trees are sparsified by their Haar-like wavelets.** Let $k \ge 2$. A planted
tree has a root $\circ$ joined by a single edge to the rest of the tree, every other vertex being a
leaf or having an ordered list of children; it is $k$-regular when every vertex other than $\circ$
that is not a leaf has exactly $k$ children. Its internal vertices are $\circ$ and the vertices that
are not leaves, and its internal path length $\mathrm{IPL}(T)$ is the sum over the internal vertices
$v$ of the number of edges between $v$ and $\circ$. A shape is such a tree without edge lengths, its
children still ordered (a plane tree): two shapes that differ only in the order of the children of a
vertex are distinct. For $N \ge 1$, let $T$ be uniformly distributed on the finite set of the shapes
of $k$-regular planted trees with $N$ internal vertices, and write $\mathbb P$ for this uniform
distribution. Then:

- the internal path length is $O_P(N^{3/2})$: for every $\varepsilon > 0$ there is a constant $K$
  with $\mathbb P[\mathrm{IPL}(T) > K N^{3/2}] \le \varepsilon$ for all large $N$;
- whatever positive edge lengths $\ell_T$ are attached to each shape $T$, the fraction $\zeta$ of
  vanishing entries of $\Phi^\top C \Phi$ tends to $1$ in probability: for every
  $\varepsilon > 0$, $\mathbb P[|\zeta - 1| > \varepsilon] \to 0$ as $N \to \infty$.

Here, with $L$ the leaf set of $T$ and $L(w)$ the set of the leaves below a vertex $w$, $C$ is the
phylogenetic covariance matrix of $T$ with the edge lengths $\ell_T$: its entry $C(i, j)$, for
leaves $i$ and $j$, is the sum of $\ell_T(e)$ over the edges $e$ lying on both paths from $\circ$ to
$i$ and to $j$. $\Phi$ is the matrix whose columns are the Haar-like wavelets of $T$: the constant
function $|L|^{-1/2}$ and, for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_k$, and each $1 \le n < k$, the function equal to
$\sqrt{|L(v_{n+1})| / (|L_{v,n}|\,|L^+_{v,n}|)}$ on $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$, to
$-\sqrt{|L_{v,n}| / (|L(v_{n+1})|\,|L^+_{v,n}|)}$ on $L(v_{n+1})$ and to $0$ elsewhere, where
$L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$. And $\zeta$ is the number of pairs $(\phi, \phi')$ of
wavelets with $(\Phi^\top C \Phi)(\phi, \phi') = 0$, divided by the square of the number of
wavelets.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Corollary 3.3 and its proof, p. 14; Section 1.1,
pp. 2–3. -/
theorem_wanted vanishingFraction_tendsto_one_in_probability (k : ℕ) (hk : 2 ≤ k) :
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      (#{T ∈ regularShapeFinset k N | K * (N : ℝ) ^ (3 / 2 : ℝ) < internalPathLength T} : ℝ) /
        #(regularShapeFinset k N) ≤ ε) ∧
    ∀ ℓ : ∀ T : PlantedTree Unit, T.Edge → ℝ, (∀ T e, 0 < ℓ T e) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => (#{T ∈ regularShapeFinset k N |
          ε < |vanishingFraction T (ℓ T) - 1|} : ℝ) / #(regularShapeFinset k N)) atTop (𝓝 0)

end WantedExt.Biology.Phylogenetics.HaarLikeWaveletsWanted
