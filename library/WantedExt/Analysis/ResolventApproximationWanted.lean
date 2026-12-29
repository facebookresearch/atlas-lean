/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

open scoped BigOperators ZeroAtInfty

namespace WantedExt.Analysis.ResolventApproximationWanted

/-- **Uniform approximation by a resolvent coordinate.** Let $K$ be a closed subset of
$\mathbb R$, let $z\in\mathbb C$ lie outside $\{x+i0\mid x\in K\}$, and put
$r(x)=(x-z)^{-1}$ on $K$. For every $f\in C_0(K,\mathbb C)$ and $\varepsilon>0$, there
are a finite set $S\subseteq\mathbb N^2$, with $m+n>0$ for every $(m,n)\in S$, and
complex coefficients $c_{m,n}$ such that the function
$g(x)=\sum_{(m,n)\in S}c_{m,n}r(x)^m\overline{r(x)}^{\,n}$ belongs to
$C_0(K,\mathbb C)$ and satisfies $\|f-g\|_\infty<\varepsilon$.
Here $C_0(K,\mathbb C)$ is the space of continuous complex functions on $K$ vanishing
at infinity, with the supremum norm. Here $K$ may be empty.

Source: Gerald Teschl, [*Mathematical Methods in Quantum
Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=147),
2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, Lemma 4.4, (4.20) and proof,
pp. 135–136. -/
theorem_wanted exists_resolvent_polynomial_approx
    (K : Set ℝ) (hK : IsClosed K) (z : ℂ) (hz : z ∉ Complex.ofReal '' K)
    (f : C₀(K, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    let r : K → ℂ := fun x => (((x : ℝ) : ℂ) - z)⁻¹
    ∃ S : Finset (ℕ × ℕ), ∃ c : ℕ × ℕ → ℂ,
      (∀ p ∈ S, 0 < p.1 + p.2) ∧
      ∃ g : C₀(K, ℂ),
        (∀ x : K, g x = ∑ p ∈ S, c p * r x ^ p.1 * star (r x) ^ p.2) ∧
        ‖f - g‖ < ε

end WantedExt.Analysis.ResolventApproximationWanted
