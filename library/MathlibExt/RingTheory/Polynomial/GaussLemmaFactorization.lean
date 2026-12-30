/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Descending polynomial factorizations from a fraction field

## References

[J. S. Milne, *Fields and Galois Theory* (Chapter 9, 9.22, p. 118)][milne2022fields]
(not read; unverified).
-/

open scoped nonZeroDivisors

namespace Polynomial

/-- **Gauss's lemma**. Let `A` be a unique factorization domain with fraction field `F`.
If the image of `f : A[X]` is the product of two nonconstant polynomials in `F[X]`, then
`f` is the product of two nonconstant polynomials in `A[X]`. Nonconstant means that the
natural degree is positive.

Source: [J. S. Milne, *Fields and Galois Theory* (Chapter 9, 9.22, p. 118)][milne2022fields]
(not read; unverified). -/
public theorem exists_mul_of_fraction_map_eq_mul {A F : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field F] [Algebra A F] [IsFractionRing A F]
    {f : A[X]} {g h : F[X]} (he : f.map (algebraMap A F) = g * h)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) :
    ∃ g' h' : A[X], f = g' * h' ∧ 0 < g'.natDegree ∧ 0 < h'.natDegree := by
  let : NormalizedGCDMonoid A := Classical.arbitrary _
  -- Clear denominators in `g` and take the primitive part to descend divisibility.
  let p := IsLocalization.integerNormalization A⁰ g
  obtain ⟨a, ha, (hp : p.map (algebraMap A F) = _)⟩ := IsLocalization.integerNormalization_spec A⁰ g
  rw [Algebra.smul_def, algebraMap_apply] at hp
  have ha' : algebraMap A F a ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero ha)
  have hdvd : p.primPart ∣ f := by
    apply p.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K := F)
    refine (map_dvd _ p.primPart_dvd).trans ?_
    rw [hp, he, (isUnit_C.mpr ha'.isUnit).mul_left_dvd]
    exact dvd_mul_right _ _
  obtain ⟨q, hq⟩ := hdvd
  have hdeg : p.primPart.natDegree = g.natDegree := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective (IsFractionRing.injective A F), hp,
      natDegree_C_mul ha']
  refine ⟨p.primPart, q, hq, hdeg.symm ▸ hg, ?_⟩
  have hlt : p.primPart.natDegree < f.natDegree := by
    rw [hdeg, ← natDegree_map_eq_of_injective (IsFractionRing.injective A F), he,
      natDegree_mul (ne_zero_of_natDegree_gt hg) (ne_zero_of_natDegree_gt hh)]
    exact Nat.lt_add_of_pos_right hh
  rw [hq] at hlt
  exact (lt_add_iff_pos_right _).mp (hlt.trans_le natDegree_mul_le)

end Polynomial
