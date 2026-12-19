/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.RealCyclotomicPolynomial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

namespace MetaMathlibExt

/-- Let `x` be an element of a field `K` of characteristic zero, integral over `ℤ`, with
`x ^ n = 1` for some `0 < n`. Then the minimal polynomial of `x + x⁻¹` over `ℤ` equals that of
`r + r ^ (n - 1)`, where `r` is the root of `AdjoinRoot (minpoly ℤ x)`. -/
private theorem minpoly_add_inv_eq_minpoly_root {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {x : K} (hpow : x ^ n = 1) (hint : IsIntegral ℤ x) :
    minpoly ℤ (x + x⁻¹) = minpoly ℤ (AdjoinRoot.root (minpoly ℤ x) +
      AdjoinRoot.root (minpoly ℤ x) ^ (n - 1)) := by
  have hinv : x⁻¹ = x ^ (n - 1) :=
    (eq_inv_of_mul_eq_one_right ((mul_pow_sub_one hn.ne' x).trans hpow)).symm
  -- The embedding `AdjoinRoot (minpoly ℤ x) → K` sending the root to `x`.
  let φ : AdjoinRoot (minpoly ℤ x) →ₐ[ℤ] K :=
    (Algebra.adjoin ℤ ({x} : Set K)).val.comp (minpoly.equivAdjoin hint).toAlgHom
  have hφinj : Function.Injective φ :=
    Subtype.coe_injective.comp (minpoly.equivAdjoin hint).injective
  have hroot : φ (AdjoinRoot.root (minpoly ℤ x)) = x := by
    change ((minpoly.equivAdjoin hint) (AdjoinRoot.root (minpoly ℤ x)) : K) = x
    rw [minpoly.coe_equivAdjoin hint]
    exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X
  rw [← minpoly.algHom_eq φ hφinj, map_add, map_pow, hroot, hinv]

private theorem minpoly_add_inv_eq_of_minpoly_eq {K : Type*} [Field K] [CharZero K]
    {L : Type*} [Field L] [CharZero L] {n : ℕ} (hn : 0 < n)
    {zeta : K} {omega : L}
    (hpowK : zeta ^ n = 1) (hpowC : omega ^ n = 1)
    (hmin : minpoly ℤ zeta = minpoly ℤ omega)
    (hintK : IsIntegral ℤ zeta) (hintC : IsIntegral ℤ omega) :
    minpoly ℤ (zeta + zeta⁻¹) = minpoly ℤ (omega + omega⁻¹) := by
  rw [minpoly_add_inv_eq_minpoly_root hn hpowK hintK,
    minpoly_add_inv_eq_minpoly_root hn hpowC hintC, hmin]

/-- **The real cyclotomic polynomial is the minimal polynomial of $\zeta + \zeta^{-1}$.** Let $K$
be a field of characteristic zero, let $n > 2$ be a natural number, and let $\zeta \in K$ be a
primitive $n$-th root of unity. Then the real cyclotomic polynomial $\psi_n$ equals the minimal
polynomial of $\zeta + \zeta^{-1}$ over $\mathbb{Z}$.

Proves `Wanted` entry `realCyclotomicPolynomial_eq_minpoly_trace`.

Source: Pinthira Tangsupphathawat and Vichian Laohakosol, "Minimal Polynomials of
Algebraic Cosine Values at Rational Multiples of π", Journal of Integer Sequences 19
(2016), source lines 83–90:
https://cs.uwaterloo.ca/journals/JIS/VOL19/Laohakosol/lao2.tex
source SHA-256 15e6923301658b132cd14eb587f480152fbf9dd9554ecbc6ce321216d9314455
normalized no-final-newline span SHA-256
e91ccd0347f84043d402747f2c4aaf5e6d5f22cba3840369c7fb8a8732dbe039
-/
theorem realCyclotomicPolynomial_eq_minpoly_trace {K : Type*} [Field K]
    [CharZero K] {n : ℕ} (hn : 2 < n) {zeta : K}
    (hprim : IsPrimitiveRoot zeta n) :
    realCyclotomicPolynomial n = minpoly ℤ (zeta + zeta⁻¹) := by
  have hn0 : n ≠ 0 := by omega
  have hnble : 0 < n := by omega
  have hprimC : IsPrimitiveRoot
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) n :=
    Complex.isPrimitiveRoot_exp n hn0
  have e1 : Polynomial.cyclotomic n ℤ = minpoly ℤ zeta :=
    Polynomial.cyclotomic_eq_minpoly hprim hnble
  have e2 : Polynomial.cyclotomic n ℤ =
      minpoly ℤ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) :=
    Polynomial.cyclotomic_eq_minpoly hprimC hnble
  have hmin : minpoly ℤ zeta =
      minpoly ℤ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) :=
    e1.symm.trans e2
  have hpowK : zeta ^ n = 1 := hprim.pow_eq_one
  have hpowC : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) ^ n = 1 :=
    hprimC.pow_eq_one
  have hintK : IsIntegral ℤ zeta := hprim.isIntegral hnble
  have hintC : IsIntegral ℤ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) :=
    hprimC.isIntegral hnble
  have hfin := minpoly_add_inv_eq_of_minpoly_eq hnble hpowK hpowC hmin hintK hintC
  exact hfin.symm

end MetaMathlibExt
