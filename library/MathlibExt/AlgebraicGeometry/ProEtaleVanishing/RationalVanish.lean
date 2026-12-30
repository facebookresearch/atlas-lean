/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.IntegralVanish

/-!
# Vanishing of rational `ℓ`-adic cohomology above twice the dimension

For a proper scheme `X` smooth of relative dimension `d` over an algebraically closed field `k`
and a prime `ℓ` different from the characteristic of `k`, `ℚ_ℓ ⊗ H^n(X, ℤ_ℓ) = 0` for `n > 2d`:
the integral cohomology `H^n(X, ℤ_ℓ)` already vanishes in these degrees.

## References

* SGA 4, Exposé X, Corollary 4.3 (not read; unverified), for the bound `2d` on cohomological
  dimension.
-/

@[expose] public noncomputable section

universe u

namespace WantedExt.AlgebraicGeometry.EllAdicCohomologyWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.MathlibExt.AlgebraicGeometry.EllAdicCohomology

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Let $\ell$ be a prime, $k$ an algebraically closed field of characteristic different from
$\ell$, and $X$ a proper $k$-scheme that is smooth of relative dimension $d$. Then
$\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H^n(X, \mathbb{Z}_\ell) = 0$ for every $n > 2d$. -/
theorem rationalVanish
    (k : Type u) [Field k] [IsAlgClosed k]
    (X : Over (Spec (.of k))) (d n : ℕ)
    [IsProper X.hom] [SmoothOfRelativeDimension d X.hom]
    (hℓ : ℓ ≠ ringChar k) (hn : 2 * d < n) :
    Subsingleton (RationalCohomology ℓ X.left n) :=
  have := integralVanish ℓ k X d n hℓ hn
  inferInstance

end WantedExt.AlgebraicGeometry.EllAdicCohomologyWanted
