/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cyclic product cancellation
-/

namespace MathlibExt.RingTheory.ClusterAlgebra

open Finset MvPolynomial

open Classical in
/-- Let $\sigma$ permute a nonempty finite set $I$ in a single orbit, allowing $|I|=1$.
Write $J^+=\sigma(J)$ for each subset $J$ of $I$. In the polynomial ring over $\mathbb Z$
with distinct commuting variables $u_i,v_i$ for $i\in I$, taking empty products to be $1$,

$$
\sum_{\substack{J\subseteq I\\ J\cap J^+=\varnothing}} (-1)^{|J|}
\prod_{j\in J} (u_j v_{\sigma(j)})
\prod_{i\in I\setminus(J\cup J^+)} (u_i+v_i)
= \prod_{i\in I} u_i + \prod_{i\in I} v_i.
$$

Source: [A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and
double Bruhat cells* (arXiv:math/0305434v3, §5, Lemma 5.2,
(5.6), p. 29) (not read; unverified)][berenstein2005cluster]. -/
theorem_wanted cyclic_product_cancellation {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (hσ : σ.IsCycleOn Set.univ) :
    let u : ι → MvPolynomial (ι ⊕ ι) ℤ := fun i => X (.inl i)
    let v : ι → MvPolynomial (ι ⊕ ι) ℤ := fun i => X (.inr i)
    (∑ J ∈ (univ : Finset ι).powerset with Disjoint J (J.image σ),
      (-1) ^ J.card * (∏ j ∈ J, u j * v (σ j)) *
        ∏ i ∈ univ \ (J ∪ J.image σ), (u i + v i)) = (∏ i, u i) + ∏ i, v i

end MathlibExt.RingTheory.ClusterAlgebra
