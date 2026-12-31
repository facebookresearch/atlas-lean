/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.AtPoint

import Mathlib.Tactic.Ring

/-!
# A Weierstrass division with a nonmonic remainder

In the coordinate order `(w, z)`, the polynomial variable is the first coordinate.
The degree bound on the remainder allows us to apply uniqueness for holomorphic germs.
-/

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
public theorem linear_remainder_not_weierstrass :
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
        R'.degree < 2 → f = q' * polyEmbed P + polyEmbed R' → q' = q ∧ R' = R) := by
  let z : holomorphicGermsAt (0 : Fin 1 → ℂ) := (z1 : holomorphicGerms 1)
  let ez : holomorphicGermsAt (0 : Fin 1 → ℂ) :=
    ofAnalyticAt (fun x : Fin 1 → ℂ => Complex.exp (x 0))
      (analyticAt_apply_zero (n := 0)).cexp'
  let ew : holomorphicGermsAt (0 : Fin 2 → ℂ) :=
    ofAnalyticAt (fun x : Fin 2 → ℂ => Complex.exp (x 0))
      (analyticAt_apply_zero (n := 1)).cexp'
  refine ⟨z, ez, ew, rfl, rfl, rfl, ?_⟩
  intro z₀ ez₀ ew₀ Z W f P q R
  have hz : z₀ = (z1 : holomorphicGerms 1) :=
    Subtype.ext (holomorphicGermsAt.coe_equivAtZero_zero z)
  have hez : ez₀ = ofAnalyticAt (fun x : Fin 1 → ℂ => Complex.exp (x 0))
      (analyticAt_apply_zero (n := 0)).cexp' :=
    Subtype.ext (holomorphicGermsAt.coe_equivAtZero_zero ez)
  have hz0 : evalAtZero z₀ = 0 := by rw [hz, evalAtZero_z1]
  have hne : z₀ ≠ 0 := by
    rw [hz]
    exact z1_ne_zero (n := 0)
  have hnotOne : z₀ ≠ 1 := by
    intro h
    rw [h, map_one] at hz0
    exact one_ne_zero hz0
  have hP : IsWeierstrassPolynomial P 2 := by
    refine isWeierstrassPolynomial_iff.mpr
      ⟨monic_X_pow_add_C _ (by decide : 2 ≠ 0), natDegree_X_pow_add_C, ?_⟩
    intro j hj
    change evalAtZero ((X ^ 2 + C (z₀ ^ 3)).coeff j) = 0
    rw [coeff_add, coeff_X_pow, ite_eq_right hj.ne, zero_add, coeff_C]
    split <;> simp [hz0]
  have hf : f = q * polyEmbed P + polyEmbed R := by
    simp only [f, q, P, R, Z, W, map_add, map_mul, map_pow, polyEmbed_X, polyEmbed_C]
    ring
  have hsmall : (C ez₀).degree < (C z₀ * X).degree :=
    degree_C_lt_degree_C_mul_X hne
  have hd : R.degree = 1 :=
    (degree_add_eq_left_of_degree_lt hsmall).trans (degree_C_mul_X hne)
  have hlt : R.degree < 2 := by
    rw [hd]
    decide
  have hlc : R.leadingCoeff = z₀ :=
    (leadingCoeff_add_of_degree_lt' hsmall).trans (leadingCoeff_C_mul_X z₀)
  have hc : R.coeff 0 = ez₀ := by simp [R]
  refine ⟨hP, hf, hd, hlt, hlc, hnotOne, hc, ?_, ?_, ?_⟩
  · simp [hc, hez]
  · intro k hk
    exact hnotOne (hlc.symm.trans hk.monic.leadingCoeff)
  · intro q' R' hR' hf'
    obtain ⟨hq, hr⟩ := weierstrass_division_unique hP.isRegularInZ1
      (fun _ hj => z1Coeff_taylorMap_polyEmbed_eq_zero hR' hj)
      (fun _ hj => z1Coeff_taylorMap_polyEmbed_eq_zero hlt hj)
      (hf'.symm.trans hf)
    exact ⟨hq, polyEmbed_injective hr⟩

end WantedExt.Analysis.LinearRemainderNotWeierstrassWanted
