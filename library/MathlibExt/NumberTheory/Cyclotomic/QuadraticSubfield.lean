/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.IntermediateField
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Rat.Lemmas

/-!
# The quadratic subfield of a prime cyclotomic field

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Chapter 8,
  “Application: the quadratic reciprocity law”, first paragraph, p. 143.
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

namespace CyclotomicField

open Polynomial
open scoped IntermediateField

/-- **Square root of the signed prime in a cyclotomic field.** For every odd prime $p$,
$\mathbb Q(\zeta_p)$ contains an element whose square is $(-1)^{(p-1)/2}p$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08,
Chapter 8, “Application: the quadratic reciprocity law”, p. 143. -/
theorem exists_sq_eq_signed_prime (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ x : CyclotomicField p ℚ, x ^ 2 = (-1) ^ ((p - 1) / 2) * p := by
  let K := CyclotomicField p ℚ
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ K :=
    instIsCyclotomicExtensionSingletonNatSetOfCharZero p ℚ
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)
  let ψ := AddChar.zmodChar p hζ.pow_eq_one
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := K))).2
    (quadraticChar_ne_one hc)
  refine ⟨gaussSum χ ψ, ?_⟩
  rw [gaussSum_sq hχ ((quadraticChar_isQuadratic _).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root p hζ)]
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp₂)
  simp only [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one hc, ZMod.card,
    ZMod.χ₄_eq_neg_one_pow hodd, map_pow, map_neg, map_one]
  rw [show p / 2 = (p - 1) / 2 by omega]

/-- **Generator of the unique quadratic subfield.** Let $p$ be an odd prime and let $x$ be any
square root of $(-1)^{(p-1)/2}p$ in $\mathbb Q(\zeta_p)$. Then $\mathbb Q(x)$ is the unique
intermediate field of degree two over $\mathbb Q$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08,
Chapter 8, “Application: the quadratic reciprocity law”, first paragraph, p. 143. -/
theorem adjoin_eq_quadratic_subfield (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (x : CyclotomicField p ℚ) (hx : x ^ 2 = (-1) ^ ((p - 1) / 2) * p) :
    ℚ⟮x⟯ = intermediateFieldOfFinrank p 2 hp (hp.even_sub_one hp₂).two_dvd := by
  let d : ℚ := (-1) ^ ((p - 1) / 2) * p
  have hirr : Irreducible (X ^ 2 - C d) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    rcases neg_one_pow_eq_or ℚ ((p - 1) / 2) with h | h
    · have hsq : IsSquare (p : ℚ) := ⟨b, by simpa [d, h, pow_two] using hb.symm⟩
      exact hp.not_isSquare (Rat.isSquare_natCast_iff.mp hsq)
    · have hneg : d < 0 := by simp [d, h, hp.pos]
      exact (sq_nonneg b).not_gt (hb.trans_lt hneg)
  have hroot : aeval x (X ^ 2 - C d) = 0 := by
    simp [d, hx]
  have hm := minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C d (by decide))
  apply (eq_intermediateFieldOfFinrank_iff ..).2
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x), ← hm,
    natDegree_X_pow_sub_C]

end CyclotomicField
