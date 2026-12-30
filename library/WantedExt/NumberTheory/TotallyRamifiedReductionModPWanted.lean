/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Valuation.Integers

/-!
# Reduction modulo `p` in a totally ramified extension of `ℚ_[p]`

The ring of integers of a totally ramified extension of the `p`-adic numbers of degree `e`,
taken modulo `p`, is the truncated polynomial ring `𝔽_p[t]/(t^e)`, with any uniformizer
going to `t`.

## References

* [K. Kartas, *An undecidability result for the asymptotic theory of $p$-adic fields*
  (Lemma 2.2.1, p. 6)][kartas2022undecidability]
-/

public section

set_option autoImplicit false

namespace WantedExt.NumberTheory.TotallyRamifiedReductionModPWanted

open Polynomial

/-- **Reduction modulo $p$ in a totally ramified extension.** Let $p$ be prime and let $K$ be a
field extension of $\mathbb{Q}_p$ of finite degree $e$. Let $v$ be an additive valuation on $K$
with values in $\mathbb{Z} \cup \{\infty\}$ that lies over the $p$-adic valuation, an element of
$\mathbb{Q}_p$ having nonnegative value exactly when it is a $p$-adic integer, and that is
normalized by $v(K^\times) = \mathbb{Z}$. Assume that $K/\mathbb{Q}_p$ is totally ramified,
meaning $v(p) = e$, and let $\mathcal{O}_K = \{x \in K : v(x) \ge 0\}$. Then for every
uniformizer $\pi \in \mathcal{O}_K$, meaning $v(\pi) = 1$, there is a ring isomorphism
$\mathcal{O}_K/p\mathcal{O}_K \cong \mathbb{F}_p[t]/(t^e)$ sending the class of $\pi$ to the
class of the indeterminate $t$, where $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$.

Source: [K. Kartas, *An undecidability result for the asymptotic theory of $p$-adic fields*
(Lemma 2.2.1, p. 6)][kartas2022undecidability]. -/
theorem_wanted exists_ringEquiv_quotient_p (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (v : AddValuation K (WithTop ℤ))
    (hv : ∀ x : ℚ_[p], 0 ≤ v (algebraMap ℚ_[p] K x) ↔ 0 ≤ Padic.addValuation x)
    (hnorm : ∀ n : ℤ, ∃ x : K, v x = n)
    (hram : v (p : K) = (Module.finrank ℚ_[p] K : ℤ))
    (π : (AddValuation.toValuation v).integer) (hπ : v (π : K) = 1) :
    let O := (AddValuation.toValuation v).integer
    ∃ φ : O ⧸ Ideal.span {(p : O)} ≃+*
        (ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ Module.finrank ℚ_[p] K},
      φ (Ideal.Quotient.mk _ π) = Ideal.Quotient.mk _ X

end WantedExt.NumberTheory.TotallyRamifiedReductionModPWanted
