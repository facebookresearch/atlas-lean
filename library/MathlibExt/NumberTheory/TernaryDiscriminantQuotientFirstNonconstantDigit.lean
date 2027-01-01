/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The first nonconstant ternary digit in the discriminant quotient of level three
-/

namespace DiscriminantQuotient
open Finset PowerSeries ArithmeticFunction
private abbrev S :=
  PowerSeries ℤ

private def chi (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private noncomputable def a : S :=
  PowerSeries.mk (fun k => -chi k)

private lemma difference : (1 - (X : S) ^ 3) * a = X ^ 2 - X := by
  ext n; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', map_sub, coeff_X_pow, coeff_X]
  simp only [a, coeff_mk]; by_cases h : n < 3
  · interval_cases n <;> decide
  · have eq : (n - 3) % 3 = n % 3 := by omega
    simp [chi, eq, show 3 ≤ n by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]

private noncomputable def factor (j : ℕ) : S :=
  if h : j = 0 then 0 else PowerSeries.expand j h a

private lemma coeffFactor (j n : ℕ) (hj : j ≠ 0) :
    coeff n (factor j) = if j ∣ n then -chi (n / j) else 0 := by
  simp [factor, hj, PowerSeries.coeff_expand, a]

private lemma localFactor (j : ℕ) (hj : j ≠ 0) :
    (1 - X ^ (3 * j) : S) * (1 + 3 * factor j) = (1 - X ^ j) ^ 3 := by
  have e := congrArg (PowerSeries.expand (R := ℤ) j hj) difference
  rw [map_mul, map_sub, map_one, map_pow, expand_X, map_sub, map_pow, expand_X] at e
  rw [factor, dite_eq_right hj]; linear_combination (norm := ring_nf) 3 * e

private abbrev idx (n : ℕ) :=
  Icc 1 n

private noncomputable def partProd (n : ℕ) : S :=
  ∏ j ∈ idx n, (1 + 3 * factor j) ^ 24

private lemma coeffSum (n : ℕ) (hn : 0 < n) :
    coeff n (∑ j ∈ idx n, factor j) = -∑ j ∈ n.divisors, chi j := by
  rw [map_sum]
  calc
    _ = ∑ j ∈ idx n, if j ∣ n then -chi (n / j) else 0 :=
      sum_congr rfl (fun j hj => coeffFactor _ _ (by have := (mem_Icc.mp hj).1; omega))
    _ = -∑ j ∈ n.divisors, chi j := by
      rw [← sum_filter]
      have eq : {j ∈ idx n | j ∣ n} = n.divisors := by
        ext j
        simp only [mem_filter, idx, mem_Icc, Nat.mem_divisors]
        exact
          ⟨fun h => ⟨h.2, hn.ne'⟩, fun h =>
            ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h.1⟩⟩
      rw [eq, sum_neg_distrib, Nat.sum_div_divisors]

private lemma firstPow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ t : R, (1 + 9 * x) ^ n = 1 + 9 * ((n : R) * x + 3 * t) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, h⟩ := ih
    exact ⟨t + 3 * ((n : R) * x + 3 * t) * x, by rw [pow_succ, h, Nat.cast_succ]; ring⟩

private lemma seed {R : Type*} [CommRing R] (x : R) :
    ∃ t : R, (1 + 3 * x) ^ 24 = 1 + 9 * (8 * x + 3 * t) := by
  let y := x + 3 * (x ^ 2 + x ^ 3)
  have e : (1 + 3 * x) ^ 3 = 1 + 9 * y := by dsimp [y]; ring
  obtain ⟨t, h⟩ := firstPow y 8
  refine ⟨8 * (x ^ 2 + x ^ 3) + t, ?_⟩
  rw [show 24 = 3 * 8 by decide, pow_mul, e, h]; dsimp [y]; ring

private lemma product {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    ∃ t : R, ∏ j ∈ s, (1 + 3 * f j) ^ 24 = 1 + 9 * (8 * ∑ j ∈ s, f j + 3 * t) := by
  classical
    induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨p, P⟩ := seed (f j); obtain ⟨t, h⟩ := ih
    refine ⟨p + t + 3 * (8 * f j + 3 * p) * (8 * ∑ i ∈ s, f i + 3 * t), ?_⟩
    rw [prod_insert hj, sum_insert hj, P, h]; ring

private lemma deeper {R : Type*} [CommRing R] (x b : R)
    (start : ∃ t : R, x = 1 + 9 * (b + 3 * t)) (r : ℕ) :
    ∃ t : R, x ^ (3 ^ r) = 1 + 3 ^ (r + 2) * (b + 3 * t) := by
  induction r with
  | zero => norm_num; exact start
  | succ r ih =>
    obtain ⟨t, h⟩ := ih; let z := b + 3 * t
    refine ⟨t + 3 ^ (r + 1) * z ^ 2 + 3 ^ (2 * r + 2) * z ^ 3, ?_⟩
    rw [pow_succ 3 r, pow_mul, h]
    rw [show 2 * r + 2 = (r + 1) + (r + 1) by omega, pow_add]; dsimp [z]; ring

private lemma digit (n r : ℕ) (hn : 0 < n) :
    ∃ c : ℤ,
      coeff n ((partProd n) ^ (3 ^ r)) = 3 ^ (r + 2) * c ∧
        (c : ZMod 3) = (sigma 1 n : ℕ) := by
  obtain ⟨t, h⟩ := deeper _ _ (product (idx n) factor) r
  change (partProd n) ^ (3 ^ r) = _ at h
  let c := 8 * coeff n (∑ j ∈ idx n, factor j) + 3 * coeff n t; refine ⟨c, ?_, ?_⟩
  · rw [h, map_add, coeff_one, ite_eq_right hn.ne', zero_add,
      show (3 : S) ^ (r + 2) = C ((3 : ℤ) ^ (r + 2)) by rw [map_pow, map_ofNat],
      coeff_C_mul, map_add, coeff_ofNat_mul, coeff_ofNat_mul]
  · dsimp [c]; rw [coeffSum n hn, sigma_one_apply]; push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero,
      show (8 : ZMod 3) = -1 by
    decide, neg_one_mul, neg_neg]
    apply sum_congr rfl; intro j _
    have e : ((j : ℕ) : ZMod 3) = ((j % 3 : ℕ) : ZMod 3) := by simp
    rw [e]; have h : j % 3 < 3 := Nat.mod_lt _ (by decide); unfold chi
    interval_cases k : j % 3 <;> decide

private noncomputable def den (n : ℕ) : S :=
  ∏ j ∈ idx n, (1 - X ^ (3 * j)) ^ 24

private noncomputable def num (n : ℕ) : S :=
  ∏ j ∈ idx n, (1 - X ^ j) ^ 72

private lemma identity (n : ℕ) : partProd n * den n = num n := by
  rw [partProd, den, num, ← prod_mul_distrib]; apply prod_congr rfl; intro j hj
  have jn : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  rw [← mul_pow, mul_comm, localFactor j jn, ← pow_mul]

private lemma trueDigit (f : S) (n r : ℕ) (hn : 0 < n)
    (tr : (X : S) ^ (n + 1) ∣ f * den n - num n) :
    ∃ c : ℤ, coeff n (f ^ (3 ^ r)) = 3 ^ (r + 2) * c ∧ (c : ZMod 3) = (sigma 1 n : ℕ) := by
  have unit : IsUnit (den n) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have e : constantCoeff (den n) = 1 := by
      rw [den, map_prod]; apply prod_eq_one; intro j hj
      have jn : 3 * j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      simp [jn]
    rw [e]; exact isUnit_one
  rw [← identity, ← sub_mul] at tr
  have d : (X : S) ^ (n + 1) ∣ f - partProd n := by
    obtain ⟨v, hv⟩ := unit
    rw [← hv] at tr; have p := dvd_mul_of_dvd_left tr (↑(v⁻¹) : S)
    simpa only [mul_assoc, Units.mul_inv, mul_one] using p
  have eq :=
    PowerSeries.X_pow_dvd_iff.mp (d.trans (sub_dvd_pow_sub_pow _ _ (3 ^ r))) n (by omega)
  rw [map_sub, sub_eq_zero] at eq; rw [eq]; exact digit n r hn

private lemma geo (z : ZMod 3) (m : ℕ) :
    (∑ j ∈ range (m + 1), z ^ j) ≠ 0 ↔ (z = 1 → m % 3 ≠ 2) ∧ (z = 2 → Even m) := by
  have cases : z = 0 ∨ z = 1 ∨ z = -1 :=
    (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1) _
  rcases cases with rfl | rfl | rfl
  · simp [zero_pow_eq, show (0 : ZMod 3) ≠ 2 by decide]
  · simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have e : ((m + 1 : ℕ) : ZMod 3) ≠ 0 ↔ m % 3 ≠ 2 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; omega
    simpa [show (1 : ZMod 3) ≠ 2 by decide] using e
  · have alt : ∀ n : ℕ, (∑ j ∈ range n, (-1 : ZMod 3) ^ j) = if Even n then 0 else 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]; rcases Nat.even_or_odd n with ev | od
        · rw [ev.neg_one_pow]; simp [ev, Nat.even_add_one]
        · rw [od.neg_one_pow]; simp [Nat.not_even_iff_odd.mpr od, Nat.even_add_one]
    rw [alt]; have b : (-1 : ZMod 3) = 2 := by decide
    by_cases e : Even m <;> simp [b, show (2 : ZMod 3) ≠ 1 by decide, Nat.even_add_one, e]

private lemma support (n : ℕ) (hn : 0 < n) :
    ((sigma 1 n : ℕ) : ZMod 3) ≠ 0 ↔
      ∀ p ∈ n.primeFactors,
        ((p : ZMod 3) = 1 → n.factorization p % 3 ≠ 2) ∧
          ((p : ZMod 3) = 2 → Even (n.factorization p)) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn.ne']
  push_cast
  simpa only [one_mul, mul_one, prod_ne_zero_iff] using
    (show
      (∀ p ∈ n.primeFactors,
          (∑ j ∈ range (n.factorization p + 1), (p : ZMod 3) ^ j) ≠ 0) ↔
        _
      from forall₂_congr fun (p : ℕ) _ => geo (p : ZMod 3) (n.factorization p))

/-- **The first nonconstant ternary digit of a discriminant quotient.** Take the
normalized discriminant cubed at the argument and divide by the discriminant
at three times the argument. For every positive Fourier index and every
nonnegative $r$, the coefficient in the $3^r$-th power of this quotient is a
multiple of $3^{r+2}$. After division the residue modulo three is the divisor
sum of the quadratic character modulo three, equivalently the ordinary sum
of divisors modulo three. The bound is sharp at the first coefficient.

The digit is nonzero precisely when every prime divisor congruent to two
modulo three occurs to an even exponent and no prime divisor congruent to one
occurs to an exponent congruent to two. Use Jacobi’s product for the normalized
discriminant: through degree $n$ the quotient times the product of the factors
$(1-q^{3j})^{24}$ agrees with the product of $(1-q^j)^{72}$ for $1\le j\le n$.
Only this integral series comparison is needed; the divisibility is proved
at all indices, not extrapolated from a finite expansion.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=57),
Theorem 4.21, pp. 57–58. The ternary digit and its support are deductions from
the product identity. -/
public theorem ternary_discriminant_quotient_first_nonconstant_digit (f : PowerSeries ℤ)
    (productComparison :
      ∀ n : ℕ,
        (X : PowerSeries ℤ) ^ (n + 1) ∣
          f * (∏ j ∈ Icc 1 n, (1 - X ^ (3 * j)) ^ 24) -
            (∏ j ∈ Icc 1 n, (1 - X ^ j) ^ 72)) :
    (∀ n r : ℕ,
        0 < n →
          ∃ c : ℤ,
            coeff n (f ^ (3 ^ r)) = 3 ^ (r + 2) * c ∧
              (c : ZMod 3) = (∑ j ∈ n.divisors, (j : ZMod 3)) ∧
                ((c : ZMod 3) ≠ 0 ↔
                  ∀ p ∈ n.primeFactors,
                    ((p : ZMod 3) = 1 → n.factorization p % 3 ≠ 2) ∧
                      ((p : ZMod 3) = 2 → Even (n.factorization p)))) ∧
      ∀ r : ℕ, ¬(3 : ℤ) ^ (r + 3) ∣ coeff 1 (f ^ (3 ^ r)) := by
  constructor
  · intro n r hn; obtain ⟨c, h, d⟩ := trueDigit f n r hn (productComparison n)
    exact ⟨c, h, by rw [d, sigma_one_apply, Nat.cast_sum], d ▸ support n hn⟩
  · intro r; obtain ⟨c, h, d⟩ := trueDigit f 1 r (by decide) (productComparison 1)
    rw [sigma_one] at d
    rw [h, show r + 3 = (r + 2) + 1 by omega, pow_succ,
      mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (r + 2) ≠ 0)]
    intro bad
    have eq : (c : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr bad
    rw [d] at eq; exact (by decide : (1 : ZMod 3) ≠ 0) eq


end DiscriminantQuotient
