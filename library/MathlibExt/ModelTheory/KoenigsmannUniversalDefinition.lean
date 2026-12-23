/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP
import MathlibExt.Algebra.Quaternion.IntegralitySets
import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddPrimeFromReciprocity
import MathlibExt.NumberTheory.Rat.SemilocalRingsByClassModEight

/-!
# Koenigsmann's universal definition of the integers in the rationals

One polynomial equation with integer coefficients and rational witnesses defines the nonintegers
in `ℚ`.

## References

* [J. Koenigsmann, *Defining ℤ in ℚ* (Theorem 1 and Corollary 2)][koenigsmann2016defining]
-/

namespace MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted

open MvPolynomial Rat MetaMathlibExt
open scoped Pointwise

-- An auxiliary prime in a nonsquare class modulo p and in the class 3 modulo 4.
private theorem auxiliary_prime (p : ℕ) [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    ∃ q > p, q.Prime ∧ q % 4 = 3 ∧ legendreSym p q = -1 := by
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  have hr₀ : r ≠ 0 := fun h => hr (h ▸ IsSquare.zero)
  have hcp : p.Coprime 4 := (hp.out.coprime_iff_not_dvd).2 (by
    change ¬ p ∣ 2 ^ 2
    exact fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      (hp.out.dvd_of_dvd_pow h)))
  obtain ⟨s, hs₁, hs₂⟩ := Nat.chineseRemainder hcp r.val 3
  have hs : s.Coprime (p * 4) := Nat.Coprime.mul_right
    ((ZMod.isUnit_iff_coprime _ _).1 (by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hs₁, ZMod.natCast_zmod_val]
      exact hr₀.isUnit))
    (by rw [Nat.coprime_iff_gcd_eq_one, hs₂.gcd_eq]; decide)
  obtain ⟨q, hqp, hq, hqs⟩ := Nat.forall_exists_prime_gt_and_modEq p
    (mul_ne_zero hp.out.ne_zero (by decide)) hs
  refine ⟨q, hqp, hq, (hqs.of_dvd (dvd_mul_left _ _)).trans hs₂,
    (legendreSym.eq_neg_one_iff' p).2 ?_⟩
  rwa [(ZMod.natCast_eq_natCast_iff _ _ _).2 ((hqs.of_dvd (dvd_mul_right _ _)).trans hs₁),
    ZMod.natCast_zmod_val]

-- A 2-adic integral parameter gives a unit congruent to 3 or 7 modulo 8.
private theorem dyadic_unit {s : ℚ} (hs : padicNorm 2 s ≤ 1) :
    ∃ u : ℤ_[2]ˣ, ((u : ℤ_[2]) : ℚ_[2]) = (3 + 4 * s : ℚ) ∧
      (PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7) := by
  let z : ℤ_[2] := ⟨(s : ℚ_[2]), by
    rw [PadicInt.mem_subring_iff, Padic.eq_padicNorm]
    exact_mod_cast hs⟩
  let w : ℤ_[2] := 3 + 4 * z
  have hw : IsUnit w := by
    by_contra h
    have hmem : w ∈ IsLocalRing.maximalIdeal ℤ_[2] := h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
    simp only [w, map_add, map_mul, map_ofNat] at hmem
    exact (by decide : ∀ x : ZMod 2, 3 + 4 * x ≠ 0) _ hmem
  refine ⟨hw.unit, ?_, ?_⟩
  · rw [hw.unit_spec]
    push_cast [w]
    rfl
  · rw [hw.unit_spec]
    simp only [w, map_add, map_mul, map_ofNat]
    exact (by decide : ∀ x : ZMod 8, 3 + 4 * x = 3 ∨ 3 + 4 * x = 7) _

-- A real-split quaternion algebra ramified at 2 must also ramify at an odd prime.
private theorem odd_ramified {a b s r : ℚ} (ha : a ≠ 0) (hb : 0 < b)
    (hs : padicNorm 2 s ≤ 1) (hr : padicNorm 2 r ≤ 1) (has : a = 3 + 4 * s)
    (hbr : b = 3 + 4 * r) : ∃ p ∈ quaternionRamifiedPrimes a b, (p : ℕ) ≠ 2 := by
  let A := Units.mk0 a ha
  let B := Units.mk0 b hb.ne'
  obtain ⟨u, hu, hu8⟩ := dyadic_unit hs
  obtain ⟨v, hv, hv8⟩ := dyadic_unit hr
  rw [← has] at hu
  rw [← hbr] at hv
  have h₂ : padicHilbertSymbol 2 (Units.map (Rat.castHom ℚ_[2]).toMonoidHom A)
      (Units.map (Rat.castHom ℚ_[2]).toMonoidHom B) = -1 := by
    rw [padicHilbertSymbol.eq_formula_two _ _ 0 0 u v (by simpa [A] using hu.symm)
      (by simpa [B] using hv.symm)]
    rcases hu8 with h | h <;> rcases hv8 with k | k <;> rw [h, k] <;> decide
  obtain ⟨p, hp₂, hp⟩ := Rat.exists_odd_prime_padicHilbertSymbol_eq_neg_one (b := B) hb h₂
  exact ⟨p, (Rat.mem_quaternionRamifiedPrimes_iff A B p).2 hp, hp₂⟩

-- Choose the sign of p so that it is both 3 modulo 4 and a square at the auxiliary prime.
private theorem signed_prime {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp₂ : p ≠ 2) (hpq : p < q) (hq₄ : q % 4 = 3) (hqp : legendreSym p q = -1) :
    ∃ a : ℤ, (a = p ∨ a = -(p : ℤ)) ∧ a % 4 = 3 ∧ IsSquare (a : ZMod q) := by
  have hq₂ : q ≠ 2 := by omega
  have hp₀ : (p : ZMod q) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt hp.out.pos hpq
    ((ZMod.natCast_eq_zero_iff _ _).1 h)
  rcases Nat.odd_mod_four_iff.mp ((hp.out.eq_two_or_odd).resolve_left hp₂) with h₁ | h₃
  · refine ⟨-(p : ℤ), Or.inr rfl, by omega, ?_⟩
    have hneg : legendreSym q (-1) = -1 := (legendreSym.eq_neg_one_iff q).2 (by
      simpa [ZMod.exists_sq_eq_neg_one_iff] using hq₄)
    apply (legendreSym.eq_one_iff q (by simpa using hp₀)).1
    rw [neg_eq_neg_one_mul, legendreSym.mul, hneg, legendreSym.quadratic_reciprocity_one_mod_four
      h₁ hq₂, hqp]
    decide
  · refine ⟨p, Or.inl rfl, by omega, (legendreSym.eq_one_iff q (by simpa using hp₀)).1 ?_⟩
    rw [legendreSym.quadratic_reciprocity_three_mod_four h₃ hq₄, hqp, neg_neg]

-- When a is a nonzero square modulo q, division by q preserves integrality at Δ(a,q).
private theorem inv_auxiliary_mem {a : ℤ} {q : ℕ} [hq : Fact q.Prime] (hq₂ : q ≠ 2)
    (ha : ¬(q : ℤ) ∣ a) (hsq : IsSquare (a : ZMod q)) :
    (q : ℚ)⁻¹ ∈ integralAtPrimes (quaternionRamifiedPrimes a q) := by
  have hres : residueUnitPart q (a : ℚ) = a := by
    simpa using residueUnitPart_pow_mul_intCast (p := q) (k := 0) ha
  have hval : padicValRat q (a : ℚ) = 0 := by
    simpa using padicValRat_pow_mul_intCast (p := q) (k := 0) ha
  have ha₀ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => ha (h ▸ dvd_zero _)
  have hq₀ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
  intro l hl
  have hlPrime : Fact l.val.Prime := ⟨l.prop⟩
  have hlq : l.val ≠ q := by
    rintro he
    obtain rfl : l = (⟨q, hq.out⟩ : Nat.Primes) := Subtype.ext he
    have hbad := (mem_quaternionRamifiedPrimes_iff_of_ne_two ha₀ hq₀ ⟨q, hq.out⟩ hq₂).1 hl
    change (Odd (padicValRat q (a : ℚ)) ∧ _) ∨ (_ ∧ _ ∧ ¬IsSquare (residueUnitPart q a)) ∨
      (Odd (padicValRat q (a : ℚ)) ∧ _) at hbad
    simp [hval, hres, hsq] at hbad
  rw [inv_eq_one_div, padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff q).2
    (fun h => hlq ((Nat.prime_dvd_prime_iff_eq l.prop hq.out).1 h))]
  norm_num

-- Bézout for the reduced numerator and denominator gives 1/p in ℤ + tℤ.
private theorem denominator_witness (t : ℚ) {p : ℕ} (hp : p ∣ t.den) :
    ∃ m n : ℤ, (p : ℚ) * (m + t * n) = 1 := by
  obtain ⟨k, hk⟩ := hp
  have hcop : IsCoprime t.num (t.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
    simpa [Int.gcd] using t.reduced.gcd_eq_one)
  obtain ⟨c, d, hcd⟩ := hcop
  refine ⟨d * k, c * k, ?_⟩
  have ht : t * (t.den : ℚ) = t.num := (eq_div_iff (by exact_mod_cast t.den_ne_zero)).1
    (Rat.num_div_den t).symm
  have hden : (t.den : ℚ) = p * k := by exact_mod_cast hk
  have hcd' : (c : ℚ) * t.num + d * t.den = 1 := by exact_mod_cast hcd
  push_cast
  rw [← ht, hden] at hcd'
  linarith only [hcd']

private theorem valuation_zero_of_integral_inverse {p : ℕ} [hp : Fact p.Prime] {a u : ℚ}
    (ha : padicNorm p a ≤ 1) (hu : padicNorm p u ≤ 1) (hau : a * u = 1) :
    padicValRat p a = 0 := by
  have hn := congrArg (padicNorm p) hau
  rw [padicNorm.mul, padicNorm.one] at hn
  have he : padicNorm p a = 1 := ha.antisymm <| calc
    1 = padicNorm p a * padicNorm p u := hn.symm
    _ ≤ padicNorm p a * 1 := mul_le_mul_of_nonneg_left hu (padicNorm.nonneg _)
    _ = _ := mul_one _
  have ha₀ : a ≠ 0 := by rintro rfl; simp at hau
  rw [padicNorm.eq_zpow_of_ne_zero ha₀] at he
  have hp₁ : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hv := zpow_right_injective₀ (zero_lt_one.trans hp₁) hp₁.ne'
    (he.trans (zpow_zero _).symm)
  omega

-- Use T + T so the uniform Diophantine result for two trace-sum sets applies directly.
private abbrev traceRing (a b : ℚ) := reducedTraceSumSet a b + reducedTraceSumSet a b

private theorem traceRing_eq {a b : ℚ} (ha : a ≠ 0) (hb : 0 < b) :
    traceRing a b = integralAtPrimes (quaternionRamifiedPrimes a b) := by
  simpa only [Set.inter_self] using
    reducedTraceSumSet_add_reducedTraceSumSet ha hb.ne' ha hb.ne' (Or.inr (Or.inl hb))

private def dyadicCertificate (t u v : ℚ) : Prop :=
  padicNorm 2 u ≤ 1 ∧ padicNorm 2 v ≤ 1 ∧ 2 * (u + t * v) = 1

private def oddCertificate (t a b u v s r b₁ b₂ b₃ b₄ : ℚ) : Prop :=
  padicNorm 2 s ≤ 1 ∧ padicNorm 2 r ≤ 1 ∧ a = 3 + 4 * s ∧ b = 3 + 4 * r ∧
    b = b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2 ∧ a * b * (u + t * v) = 1 ∧
    a ∈ traceRing a b ∧ b ∈ traceRing a b ∧ u ∈ traceRing a b ∧ v ∈ traceRing a b

private theorem dyadicCertificate_excludes_int (z : ℤ) (u v : ℚ) :
    ¬dyadicCertificate z u v := by
  rintro ⟨hu, hv, he⟩
  have h := valuation_zero_of_integral_inverse (p := 2) (a := 2)
    (by simpa using padicNorm.of_int (p := 2) 2)
    (padicNorm.nonarchimedean.trans (max_le hu (by
      rw [padicNorm.mul]
      simpa using mul_le_mul (padicNorm.of_int z) hv (padicNorm.nonneg _) zero_le_one))) he
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by decide)] at h
  contradiction

private theorem oddCertificate_excludes_int (z : ℤ) (a b u v s r b₁ b₂ b₃ b₄ : ℚ) :
    ¬oddCertificate z a b u v s r b₁ b₂ b₃ b₄ := by
  rintro ⟨hs, hr, has, hbr, hsq, he, ha, hb, hu, hv⟩
  have ha₀ : a ≠ 0 := by rintro rfl; simp at he
  have hb₀ : b ≠ 0 := by rintro rfl; simp at he
  have hbpos : 0 < b := lt_of_le_of_ne (hsq ▸ by positivity) hb₀.symm
  obtain ⟨p, hp, hp₂⟩ := odd_ramified ha₀ hbpos hs hr has hbr
  have hpPrime : Fact p.val.Prime := ⟨p.prop⟩
  rw [traceRing_eq ha₀ hbpos] at ha hb hu hv
  let R := integralAtPrimesSubring (quaternionRamifiedPrimes a b)
  have hsum : u + z * v ∈ R := R.add_mem hu (R.mul_mem (intCast_mem_integralAtPrimes _ z) hv)
  have hva := valuation_zero_of_integral_inverse (ha p hp) ((R.mul_mem hb hsum) p hp)
    (by rwa [← mul_assoc])
  have hvb := valuation_zero_of_integral_inverse (hb p hp) ((R.mul_mem ha hsum) p hp)
    (by rwa [← mul_assoc, mul_comm b a])
  exact not_mem_quaternionRamifiedPrimes_of_padicValRat_eq_zero ha₀ hb₀ p hp₂ hva hvb hp

-- The auxiliary q splits, so q⁻¹ belongs to the trace ring. It need not divide t.den.
private theorem oddCertificate_of_dvd (t : ℚ) {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2)
    (hd : p ∣ t.den) : ∃ a b u v s r b₁ b₂ b₃ b₄, oddCertificate t a b u v s r b₁ b₂ b₃ b₄ := by
  obtain ⟨q, hpq, hq, hq₄, hqp⟩ := auxiliary_prime p hp₂
  have hqPrime : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, hsign, ha₄, hsq⟩ := signed_prime hp₂ hpq hq₄ hqp
  have hnd : ¬(q : ℤ) ∣ a := by
    rcases hsign with rfl | rfl <;>
      simpa only [Int.natCast_dvd_natCast, dvd_neg] using Nat.not_dvd_of_pos_of_lt hp.out.pos hpq
  have ha₀ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => hnd (h ▸ dvd_zero _)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hinv := inv_auxiliary_mem (by omega : q ≠ 2) hnd hsq
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, (a : ℚ) * (m + t * n) = 1 := by
    obtain ⟨m, n, he⟩ := denominator_witness t hd
    rcases hsign with rfl | rfl
    · exact ⟨m, n, he⟩
    · exact ⟨-m, -n, by push_cast; linarith only [he]⟩
  obtain ⟨b₁, b₂, b₃, b₄, hb⟩ := (exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff (-(q : ℚ))).2
    (neg_nonpos.2 hqpos.le)
  refine ⟨a, q, m * (q : ℚ)⁻¹, n * (q : ℚ)⁻¹, ((a / 4 : ℤ) : ℚ), ((q / 4 : ℕ) : ℚ),
    b₁, b₂, b₃, b₄, padicNorm.of_int _, by exact_mod_cast padicNorm.of_int (p := 2) (q / 4 : ℕ),
    ?_, ?_, by linarith, ?_, ?_⟩
  · exact_mod_cast (by omega : a = 3 + 4 * (a / 4))
  · exact_mod_cast (by omega : q = 3 + 4 * (q / 4))
  · field_simp [hqpos.ne']
    linarith only [hmn]
  · rw [traceRing_eq ha₀ hqpos]
    let R := integralAtPrimesSubring (quaternionRamifiedPrimes a q)
    exact ⟨intCast_mem_integralAtPrimes _ _,
      by exact_mod_cast intCast_mem_integralAtPrimes _ (q : ℤ),
      R.mul_mem (intCast_mem_integralAtPrimes _ m) hinv,
      R.mul_mem (intCast_mem_integralAtPrimes _ n) hinv⟩

private def certificates : Set (Fin 11 → ℚ) :=
  {x | dyadicCertificate (x 0) (x 3) (x 4) ∨
    oddCertificate (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)}

private theorem exists_certificate {t : ℚ} :
    t ∉ Set.range ((↑) : ℤ → ℚ) ↔ ∃ x ∈ certificates, x 0 = t := by
  constructor
  · intro ht
    have hd : t.den ≠ 1 := fun h => ht ⟨t.num, Rat.intCast_num_of_den_eq_one h⟩
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd hd
    by_cases hp₂ : p = 2
    · subst p
      obtain ⟨m, n, h⟩ := denominator_witness t hpt
      exact ⟨![t, 0, 0, m, n, 0, 0, 0, 0, 0, 0], Or.inl ⟨padicNorm.of_int m,
        padicNorm.of_int n, h⟩, rfl⟩
    · have hpPrime : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, b, u, v, s, r, b₁, b₂, b₃, b₄, h⟩ := oddCertificate_of_dvd t hp₂ hpt
      exact ⟨![t, a, b, u, v, s, r, b₁, b₂, b₃, b₄], Or.inr h, rfl⟩
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz⟩
    rcases hx with h | h
    · exact dyadicCertificate_excludes_int z _ _ (hz ▸ h)
    · exact oddCertificate_excludes_int z _ _ _ _ _ _ _ _ _ _ (hz ▸ h)

private abbrev CertPoly := MvPolynomial (Fin 11) ℤ

private theorem certificates_diophantine : IsDiophantine (Int.castRingHom ℚ) certificates := by
  let φ := Int.castRingHom ℚ
  have dy (i : Fin 11) : IsDiophantine φ {x : Fin 11 → ℚ | padicNorm 2 (x i) ≤ 1} := by
    simpa [reducedTraceSumSet_three_three_add_two_five] using
      isDiophantine_setOf_mem_reducedTraceSumSet_add (X i) (C 3) (C 3) (C 2) (C 5)
  have tr (i : Fin 11) : IsDiophantine φ {x : Fin 11 → ℚ | x i ∈ traceRing (x 1) (x 2)} := by
    simpa [traceRing] using isDiophantine_setOf_mem_reducedTraceSumSet_add
      (X i) (X 1) (X 2) (X 1) (X 2)
  have eqn (f g : CertPoly) : IsDiophantine φ {x | eval₂ φ x f = eval₂ φ x g} := by
    simpa only [eval₂_sub, sub_eq_zero] using isDiophantine_setOf_eval₂_eq_zero φ (f - g)
  let e : CertPoly := X 3 + X 0 * X 4
  have h₂ := (dy 3).inter ((dy 4).inter (eqn (2 * e) 1))
  have ha := eqn (X 1) (3 + 4 * X 5)
  have hb := eqn (X 2) (3 + 4 * X 6)
  have hs := eqn (X 2) (X 7 ^ 2 + X 8 ^ 2 + X 9 ^ 2 + X 10 ^ 2)
  have he := eqn (X 1 * X 2 * e) 1
  have hR := (tr 1).inter ((tr 2).inter ((tr 3).inter (tr 4)))
  have ho := (dy 5).inter ((dy 6).inter (ha.inter (hb.inter (hs.inter (he.inter hR)))))
  convert h₂.union ho using 1
  ext x
  simp only [certificates, Set.mem_ofPred_eq, dyadicCertificate, oddCertificate, Set.mem_union,
    Set.mem_inter_iff, e, ← coe_eval₂Hom, map_one, map_ofNat, map_add, map_mul, map_pow,
    eval₂Hom_X']

public section

/-- **Koenigsmann: `ℚ ∖ ℤ` is Diophantine over `ℚ`.** There are a positive integer `n` and a
polynomial `f` with integer coefficients in the variables `t, x₁, …, xₙ` such that a rational
number `t` is not an integer if and only if `f(t, x₁, …, xₙ) = 0` for some rationals
`x₁, …, xₙ`.

J. Koenigsmann, "Defining ℤ in ℚ", Ann. of Math. 183 (2016), Theorem 1, states: there is a
positive integer `n` and a polynomial `g ∈ ℤ[t; x₁, …, xₙ]` such that for any `t ∈ ℚ`,
`t ∈ ℤ` if and only if `g(t; x₁, …, xₙ) ≠ 0` for all `x₁, …, xₙ ∈ ℚ`: a universal definition
of `ℤ` in `ℚ`. Negating both sides gives this statement with `f = g`, which is the paper's
Corollary 2: `ℚ ∖ ℤ` is diophantine in `ℚ`. -/
theorem not_mem_range_intCast_iff_exists_eval_eq_zero_koenigsmann :
    ∃ n : ℕ, 0 < n ∧ ∃ f : MvPolynomial (Fin 1 ⊕ Fin n) ℤ, ∀ t : ℚ,
      t ∉ Set.range ((↑) : ℤ → ℚ) ↔
        ∃ x : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => t) x) f = 0 := by
  obtain ⟨n, P, hP⟩ := (IsDiophantine.iff_single _ _).1 certificates_diophantine
  -- Keep coordinate zero free and place the other ten before the polynomial's witnesses.
  let σ : Fin 11 ⊕ Fin n → Fin 1 ⊕ Fin (10 + n) := Sum.elim
    (Fin.cases (.inl 0) (fun i => .inr (Fin.castAdd n i))) (fun j => .inr (Fin.natAdd 10 j))
  refine ⟨10 + n, by omega, rename σ P, fun t => ?_⟩
  simp only [eval₂_rename, exists_certificate (t := t)]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := (hP x).1 hx
    refine ⟨Fin.append (Fin.tail x) y, ?_⟩
    convert hy using 2
    funext i
    rcases i with i | j
    · cases i using Fin.cases <;> simp [σ, Function.comp_apply, Fin.tail, Fin.append_left]
    · simp [σ, Function.comp_apply, Fin.append_right]
  · rintro ⟨w, hw⟩
    let x : Fin 11 → ℚ := Fin.cons t (fun i : Fin 10 => w (Fin.castAdd n i))
    refine ⟨x, (hP x).2 ⟨fun j => w (Fin.natAdd 10 j), ?_⟩, rfl⟩
    convert hw using 2
    funext i
    rcases i with i | j
    · cases i using Fin.cases <;> rfl
    · rfl

end

end MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted
