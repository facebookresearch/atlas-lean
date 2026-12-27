/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The cyclotomic polynomial is monic of degree φ(n) with integer coefficients

The $n$-th cyclotomic polynomial over $\mathbb{C}$ is Mathlib's modified cyclotomic polynomial
`Polynomial.cyclotomic' n ℂ`, the product of $X - \zeta$ over the primitive $n$-th roots of unity
$\zeta \in \mathbb{C}$. This file collects that it is monic of degree $\varphi(n)$ and that its
coefficients are integers.

## Main statements

* `MathlibExt.FieldTheory.cyclotomic'_complex_monic_natDegree_totient_int_coeff`: for $n \ge 1$,
  the polynomial $\Phi_n$ is monic of degree $\varphi(n)$ and lies in $\mathbb{Z}[X]$.

## Conventions

* That the coefficients of $\Phi_n$ are integers is stated as the existence of an integer
  polynomial whose image under the ring map $\mathbb{Z} \to \mathbb{C}$ is $\Phi_n$.

## References

* [J. S. Milne, *Fields and Galois Theory* (Chapter 5, section "Cyclotomic extensions", p. 65;
  Proposition 1.14) (not read; unverified)][milne2022fields]
* [K. Conrad, *Cyclotomic extensions*
  (§5, p. 9; Theorem 5.2) (not read; unverified)][conrad2025cyclotomic]
-/

public section

open Polynomial

namespace MathlibExt.FieldTheory

/-- **The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer
coefficients.** For every integer $n \ge 1$, the $n$-th cyclotomic polynomial $\Phi_n$ is monic of
degree $\varphi(n)$, where $\varphi$ is Euler's totient function, and all of its coefficients are
integers: $\Phi_n \in \mathbb{Z}[X]$.

Source: [J. S. Milne, *Fields and Galois Theory* (Chapter 5, section "Cyclotomic extensions",
p. 65; Proposition 1.14) (not read; unverified)][milne2022fields];
[K. Conrad, *Cyclotomic extensions*
(§5, p. 9; Theorem 5.2) (not read; unverified)][conrad2025cyclotomic]. -/
theorem cyclotomic'_complex_monic_natDegree_totient_int_coeff (n : ℕ) (hn : 1 ≤ n) :
    (cyclotomic' n ℂ).Monic ∧ (cyclotomic' n ℂ).natDegree = n.totient ∧
      ∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = cyclotomic' n ℂ := by
  -- Mathlib's `Polynomial.cyclotomic'.monic`, `Polynomial.natDegree_cyclotomic'` and
  -- `Polynomial.int_coeff_of_cyclotomic'`, applied at the primitive root `exp (2πi/n)`
  -- (`Complex.isPrimitiveRoot_exp`).
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  obtain ⟨P, hP, -⟩ := int_coeff_of_cyclotomic' hζ
  exact ⟨cyclotomic'.monic n ℂ, natDegree_cyclotomic' hζ, P, hP⟩

end MathlibExt.FieldTheory
