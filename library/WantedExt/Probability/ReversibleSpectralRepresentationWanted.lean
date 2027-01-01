/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-!
# Spectral representation of a reversible transition matrix

The repository page states that a stochastic matrix $P$ on a finite nonempty set, in detailed
balance with a strictly positive probability vector $\pi$, is conjugate to a symmetric matrix,
and that it has an eigenbasis orthonormal for the weighted inner product
$\langle f, g \rangle_\pi = \sum_x f(x) g(x) \pi(x)$ which expands the ratios
$P^t(x, y) / \pi(y)$ and can be chosen to start with the constant function $1$ and the
eigenvalue $1$. This module states the result; its proof is wanted.

## Main statement

* `MathlibExt.Probability.ReversibleSpectralRepresentation.spectral_representation_of_reversible`:
  the four items of the spectral representation.

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (Section 12.1, Lemma 12.2
  (i)–(iii), p. 161 (items 2 to 4), and its proof, p. 162 (item 1))][levin2017markov] (not read;
  unverified)
-/

public section

open Matrix ProbabilityTheory

namespace MathlibExt.Probability.ReversibleSpectralRepresentation

/-- **Spectral representation of a reversible transition matrix.** Let $X$ be a finite nonempty
set and $P$ a stochastic matrix on $X$: its entries are nonnegative and each row sums to $1$. Let
$\pi$ be a probability vector on $X$ with $\pi(x) > 0$ for every $x \in X$, in detailed balance
with $P$: $\pi(x) P(x, y) = \pi(y) P(y, x)$ for all $x, y \in X$. For $f, g : X \to \mathbb{R}$
put $\langle f, g \rangle_\pi = \sum_{x \in X} f(x) g(x) \pi(x)$ and
$(Pf)(x) = \sum_{y \in X} P(x, y) f(y)$, and let $D = \operatorname{diag}(\pi)$. The
repository page states that:

1. The matrix $A = D^{1/2} P D^{-1/2}$, with entries
   $A(x, y) = \pi(x)^{1/2} \pi(y)^{-1/2} P(x, y)$, is symmetric.
2. There are real numbers $\lambda_1, \ldots, \lambda_{|X|}$ and functions
   $f_1, \ldots, f_{|X|} : X \to \mathbb{R}$, orthonormal for $\langle \cdot, \cdot \rangle_\pi$
   (so they form a basis of $\mathbb{R}^X$), with $P f_j = \lambda_j f_j$ for every $j$.
3. These functions satisfy, for every integer $t \ge 0$ and all $x, y \in X$,

   $$
   \frac{P^t(x, y)}{\pi(y)} = \sum_{j=1}^{|X|} f_j(x) f_j(y) \lambda_j^t,
   $$

   where $P^0 = I$ and $\lambda^0 = 1$; at $t = 0$ the left side is $1/\pi(x)$ if $x = y$
   and $0$ otherwise.
4. The family can be chosen with $f_1 = \mathbf{1}$, the constant function $1$, and
   $\lambda_1 = 1$.

It adds that when $|X| = 1$, $P = (1)$, $\pi = (1)$, and the families in item 2 are
$f_1 = \mathbf{1}$ and $f_1 = -\mathbf{1}$, both with $\lambda_1 = 1$.

In the statement below, the indices $1, \ldots, |X|$ are `Fin (Fintype.card X)`, with $f_1$ and
$\lambda_1$ at index $0$, and item 3 is stated for every family with the properties of item 2.
The page's stochastic matrix is Mathlib's `Matrix.rowStochastic ℝ X` on a general finite set;
the repository's `StochasticMatrix`, which the page links, is stated on $\{0, 1, \ldots, M\}$.

Source: as stated on the repository page
`graph/roadmap/Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/`
`spectral-bounds-on-mixing-times/spectral-representation-of-a-reversible-transition-matrix.md`,
which credits [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (Section 12.1,
Lemma 12.2 (i)–(iii), p. 161 (items 2 to 4), and its proof, p. 162 (item 1))][levin2017markov]
(not read; unverified). -/
theorem_wanted spectral_representation_of_reversible {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (P : Matrix X X ℝ) (hP : P ∈ rowStochastic ℝ X) (π : X → ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1) (hrev : IsDetailedBalance π P) :
    (Matrix.of fun x y ↦ Real.sqrt (π x) * (Real.sqrt (π y))⁻¹ * P x y).IsSymm ∧
    (∃ (lam : Fin (Fintype.card X) → ℝ) (f : Fin (Fintype.card X) → X → ℝ),
      (∀ i j, ∑ x, f i x * f j x * π x = if i = j then 1 else 0) ∧
        ∀ j, P *ᵥ f j = lam j • f j) ∧
    (∀ (lam : Fin (Fintype.card X) → ℝ) (f : Fin (Fintype.card X) → X → ℝ),
      (∀ i j, ∑ x, f i x * f j x * π x = if i = j then 1 else 0) →
      (∀ j, P *ᵥ f j = lam j • f j) →
      ∀ (t : ℕ) (x y : X), (P ^ t) x y / π y = ∑ j, f j x * f j y * lam j ^ t) ∧
    ∃ (lam : Fin (Fintype.card X) → ℝ) (f : Fin (Fintype.card X) → X → ℝ),
      (∀ i j, ∑ x, f i x * f j x * π x = if i = j then 1 else 0) ∧
        (∀ j, P *ᵥ f j = lam j • f j) ∧
        f ⟨0, Fintype.card_pos⟩ = 1 ∧ lam ⟨0, Fintype.card_pos⟩ = 1

end MathlibExt.Probability.ReversibleSpectralRepresentation
