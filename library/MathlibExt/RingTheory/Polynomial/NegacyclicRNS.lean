/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import MathlibExt.RingTheory.Polynomial.Negacyclic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Residue number systems for negacyclic rings

The base is a family `q` indexed by `Fin k`. `ZMod.val` gives the representative in `[0, m)`
for modulus `m ≥ 2`, while `Int.bmod` gives the centered representative in `[-m/2, m/2)`.
We use `ZMod.prodEquivPi` for the scalar Chinese remainder isomorphism and lift it through
the coefficient vectors of the quotient by `X^n + 1`. Only ring operations are transported:
lifting representatives to a larger modulus or rounding after scaling need not act separately
on the residues.

## References

- [S. Halevi, Y. Polyakov and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic
  Encryption Scheme* (December 5, 2018, §1, p. 2, and §§2–2.1, pp. 3–4)][halevi2018rns].
-/

open Finset
open scoped Function

namespace NegacyclicRing

variable {k : ℕ} (q : Fin k → ℕ) (hc : Pairwise (Nat.Coprime on q))

/-- For pairwise coprime moduli `q i ≥ 2` of product `Q`, the inverse of the scalar CRT
isomorphism sends residues `x i` to the sum modulo `Q` of `x i` times `Q / q i` times its
inverse modulo `q i`. Here `ZMod.val` chooses representatives in `[0, q i)`.

Source: [S. Halevi, Y. Polyakov and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic
Encryption Scheme* (December 5, 2018, §2, (1), and §2.1, pp. 3–4)][halevi2018rns]. The formula
with nonnegative instead of centered representatives is derived here. -/
public theorem rns_reconstruct (hq : ∀ i, 2 ≤ q i) (x : ∀ i, ZMod (q i)) :
    (ZMod.prodEquivPi q hc).symm x =
      ∑ i, let m := (∏ j, q j) / q i
           ((x i).val : ZMod (∏ j, q j)) * ((m : ZMod (q i))⁻¹).val * m := by
  have cofactor (i : Fin k) : (∏ j, q j) / q i = ∏ j ∈ univ.erase i, q j := by
    rw [← mul_prod_erase univ q (mem_univ i), Nat.mul_div_cancel_left _ (by have := hq i; omega)]
  apply (ZMod.prodEquivPi q hc).injective
  rw [RingEquiv.apply_symm_apply]
  funext i
  rw [ZMod.prodEquivPi_apply, map_sum, sum_eq_single i]
  · have hi : NeZero (q i) := ⟨by have := hq i; omega⟩
    have cop : ((∏ j, q j) / q i).Coprime (q i) := by
      rw [cofactor, Nat.coprime_prod_left_iff]
      exact fun j hj => hc (mem_erase.mp hj).1
    simp only [map_mul, map_natCast, ZMod.natCast_zmod_val, mul_assoc]
    rw [ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr cop), mul_one]
  · intro j _ hji
    have hd : q i ∣ (∏ t, q t) / q j := by
      rw [cofactor]
      exact dvd_prod_of_mem q (mem_erase.mpr ⟨Ne.symm hji, mem_univ i⟩)
    simp only [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero]
  · simp

/-- For `n ≥ 1` and an RNS base of pairwise coprime moduli `q i ≥ 2` with product `Q`,
reduce every coefficient of `(ℤ/Qℤ)[X]/(X^n + 1)` modulo each `q i`. This gives a ring
isomorphism to the product of the negacyclic rings at those moduli. Addition and
multiplication therefore operate independently in each factor. The inverse reconstructs
each coefficient by the scalar Chinese remainder isomorphism, whose inverse sum is given
by `rns_reconstruct`. The lower bound specifies the RNS convention; the construction itself
only needs coprimality.

Source: Derived here for all positive `n` from the scalar representation in [S. Halevi,
Y. Polyakov and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption Scheme*
(December 5, 2018, §2.1, p. 4, and §§3.2–3.3, pp. 10–11)][halevi2018rns]. -/
@[expose] public noncomputable def rnsRepresentation (n : ℕ) [NeZero n] (_hq : ∀ i, 2 ≤ q i) :
    NegacyclicRing (ZMod (∏ j, q j)) n ≃+* ∀ i, NegacyclicRing (ZMod (q i)) n where
  toFun a i := (coeffEquiv (ZMod (q i)) n).symm fun j =>
    ZMod.prodEquivPi q hc (coeffEquiv _ n a j) i
  invFun b := (coeffEquiv _ n).symm fun j =>
    (ZMod.prodEquivPi q hc).symm fun i => coeffEquiv _ n (b i) j
  left_inv a := by
    apply (mk_sum_monomial_eq_iff a _).mpr
    funext j
    simp only [LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
  right_inv b := by
    funext i
    apply (coeffEquiv _ n).injective
    funext j
    simp only [LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_add' a b := by
    funext i
    apply (coeffEquiv _ n).injective
    funext j
    simp only [Pi.add_apply, LinearEquiv.apply_symm_apply, map_add]
  map_mul' a b := by
    funext i
    apply (coeffEquiv _ n).injective
    funext j
    simp only [Pi.mul_apply, LinearEquiv.apply_symm_apply, coeffEquiv_mul,
      ZMod.prodEquivPi_apply, map_sub, map_sum, apply_ite, map_mul, map_zero]

/-- For positive `n` and pairwise coprime `q i ≥ 2`, coefficient `j` of component `i` of
the RNS representation is coefficient `j` of the input reduced modulo `q i`.

Source: Derived here from the scalar CRT map in [S. Halevi, Y. Polyakov and V. Shoup,
*An Improved RNS Variant of the BFV Homomorphic Encryption Scheme*
(December 5, 2018, §2.1, p. 4)][halevi2018rns]. -/
@[simp] public theorem rnsRepresentation_coeff {n : ℕ} [NeZero n] (hq : ∀ i, 2 ≤ q i)
    (a : NegacyclicRing (ZMod (∏ j, q j)) n) (i : Fin k) (j : Fin n) :
    coeffEquiv _ n (rnsRepresentation q hc n hq a i) j =
      ZMod.castHom (dvd_prod_of_mem q (mem_univ i)) (ZMod (q i)) (coeffEquiv _ n a j) := by
  simp [rnsRepresentation]

end NegacyclicRing
