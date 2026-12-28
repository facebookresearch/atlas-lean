/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.AtPoint

@[expose] public section

open Filter Topology Polynomial
open MathlibExt.SeveralComplexVariables
open holomorphicGerms

namespace WantedExt.Analysis.LinearRemainderNotWeierstrassWanted

/-- **A linear remainder that is not a Weierstrass polynomial.** In the holomorphic germs at
$(0,0) \in \mathbb C^2$, with $w$ as the polynomial variable and coefficients holomorphic germs
in $z$ at $0$, let
$f(z,w)=e^z+z^4e^w+zw^2e^w+zw$ and $P(z,w)=w^2+z^3$.
The divisor is a Weierstrass polynomial of degree two, and
$f=qP+r$ for $q(z,w)=ze^w$ and $r(z,w)=zw+e^z$.
This quotient and remainder are unique among holomorphic quotients and polynomial remainders
of degree less than two in $w$. The remainder has degree exactly one, its leading coefficient
is the germ $z$, which is not $1$, and its constant coefficient is $e^z$, whose value at
$z=0$ is $1$.
The remainder is not a Weierstrass polynomial of any degree. Coordinates are ordered $(w,z)$.

Source: Jiří Lebl,
[*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=176),
v4.5 (December 9, 2026), §6.2, worked example on printed p. 176; division and its degree
bound on p. 175; Definition 6.2.2 on p. 169. -/
public theorem_wanted linear_remainder_not_weierstrass :
    ∃ (z ez : holomorphicGermsAt (0 : Fin 1 → ℂ))
      (ew : holomorphicGermsAt (0 : Fin 2 → ℂ)),
      (z : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) =
        ((fun x : Fin 1 → ℂ => x 0) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) ∧
      (ez : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) =
        ((fun x : Fin 1 → ℂ => Complex.exp (x 0)) : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) ∧
      (ew : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ) =
        ((fun x : Fin 2 → ℂ => Complex.exp (x 0)) : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ) ∧
      let z₀ := holomorphicGermsAt.equivAtZero 0 z
      let ez₀ := holomorphicGermsAt.equivAtZero 0 ez
      let ew₀ := holomorphicGermsAt.equivAtZero 0 ew
      let Z := tailMap z₀
      let W := (z1 : holomorphicGerms 2)
      let f := tailMap ez₀ + Z ^ 4 * ew₀ + Z * W ^ 2 * ew₀ + Z * W
      let P := (X ^ 2 + C (z₀ ^ 3) : Polynomial (holomorphicGerms 1))
      let q := Z * ew₀
      let R := C z₀ * X + C ez₀
      IsWeierstrassPolynomial P 2 ∧
      f = q * polyEmbed P + polyEmbed R ∧
      R.degree = 1 ∧ R.degree < 2 ∧
      R.leadingCoeff = z₀ ∧ z₀ ≠ 1 ∧
      R.coeff 0 = ez₀ ∧ evalAtZero (R.coeff 0) = 1 ∧
      (∀ k : ℕ, ¬ IsWeierstrassPolynomial R k) ∧
      (∀ (q' : holomorphicGerms 2) (R' : Polynomial (holomorphicGerms 1)),
        R'.degree < 2 → f = q' * polyEmbed P + polyEmbed R' → q' = q ∧ R' = R)

end WantedExt.Analysis.LinearRemainderNotWeierstrassWanted
