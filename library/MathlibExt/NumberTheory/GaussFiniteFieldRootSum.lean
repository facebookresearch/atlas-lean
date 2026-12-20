/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.NumberTheory.RamanujanSum.Identities
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Gauss's sum of primitive roots in a prime field

The negative sum of the primitive roots is the second coefficient of the monic cyclotomic
polynomial. Compute it over the integers using the complex sum, then reduce the polynomial
modulo the prime. No map from the complex numbers to the residue field is needed.

## References

* H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*, Theorems 1.2
  and 1.7(5), pp. 1 and 3, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1).
-/

namespace MathlibExt.NumberTheory

open Polynomial Finset

private lemma next_of_root {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {z : R}
    (hz : IsPrimitiveRoot z n) : (cyclotomic n R).nextCoeff = -∑ u ∈ primitiveRoots n R, u := by
  classical
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz, Monic.nextCoeff_prod _ _
    (fun _ _ ↦ monic_X_sub_C _)]
  simp only [nextCoeff_X_sub_C]
  simp only [← Finset.sum_neg_distrib]

private lemma int_coeff (n : ℕ) (hn : 0 < n) :
    (cyclotomic n ℤ).nextCoeff = -ArithmeticFunction.moebius n := by
  have hc := next_of_root (Complex.isPrimitiveRoot_exp n hn.ne')
  rw [MetaMathlibExt.sum_primitiveRoots_eq_moebius, ← map_cyclotomic_int n ℂ,
    nextCoeff_map_eq_of_isUnit_leadingCoeff _
      (by rw [(cyclotomic.monic n ℤ).leadingCoeff]; exact isUnit_one)] at hc
  change ((cyclotomic n ℤ).nextCoeff : ℂ) = -((ArithmeticFunction.moebius n : ℤ) : ℂ) at hc
  exact_mod_cast hc

/-- **Gauss sum of residues of given order.** Let $p$ be prime and $d\mid p-1$. The sum in
$\mathbb F_p$ of all elements of multiplicative order $d$ is $\mu(d)$ reduced modulo $p$.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
Theorem 1.7(5), p. 3, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1), taking
prime-power exponent one. -/
public theorem sum_primitiveRoots_zmod {p d : ℕ} [hp : Fact p.Prime] (hd : d ∣ p - 1) :
    ∑ u ∈ primitiveRoots d (ZMod p), u = (ArithmeticFunction.moebius d : ZMod p) := by
  classical
  have hn := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨g, hg⟩ := (ZMod.isCyclic_units_prime hp.out).exists_ofOrder_eq_natCard
  have hgen : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
    simpa [Nat.card_eq_fintype_card, ZMod.card_units, Nat.totient_prime hp.out] using hg
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := fun H ↦ by simp [H] at hk; omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hn
  have hroot := hgen.pow_of_dvd hk0 (show k ∣ p - 1 from ⟨d, by simpa [mul_comm] using hk⟩)
  rw [hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)] at hroot
  have h := next_of_root hroot
  rw [← map_cyclotomic_int d (ZMod p), nextCoeff_map_eq_of_isUnit_leadingCoeff _
    (by rw [(cyclotomic.monic d ℤ).leadingCoeff]; exact isUnit_one), int_coeff d hd0] at h
  simpa using (congrArg Neg.neg h).symm

/-- **Sum of the primitive roots modulo a prime.** In $\mathbb F_p$, the sum over the primitive
roots of order $p-1$ equals $\mu(p-1)$.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
Theorem 1.2, p. 1, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1), for $p>3$;
the formula includes the two smaller primes. -/
public theorem gauss_sum_primitiveRoots (p : ℕ) [Fact p.Prime] :
    ∑ u ∈ primitiveRoots (p - 1) (ZMod p), u = (ArithmeticFunction.moebius (p - 1) : ZMod p) :=
  sum_primitiveRoots_zmod dvd_rfl

end MathlibExt.NumberTheory
