/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cancellation in the binary Liouville correlation

If all the products have the same sign, that sign is inherited by every divisor of the
modulus. At a prime modulus, reflection and Dirichlet approximation then make the Liouville
function on least nonnegative representatives multiplicative even *modulo* the prime.
Quadratic reciprocity rules this out for primes greater than five.

## References

* AimPL, *Sarnak's conjecture*, Section 5, Problem 5.1 (not read; unverified).
  UnsolvedMath record UM-20000670
  (`AIM-ANALYTIC_NUMBER_THEORY-0034`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0
  (not read; unverified).
* [A. P. Mangerel, *On a Goldbach-type problem for the Liouville function*, Int. Math. Res.
  Not. IMRN 2024 (Theorem 1.2)][mangerel2024goldbach] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LiouvilleBinaryCorrelationAIMAnalyticNumberTheoryProblem34Wanted

open ArithmeticFunction Finset

/-- **AimPL question on the binary Liouville correlation, for N ≥ 11.** The proposition that
for every natural number $N \ge 11$,
$\left|\sum_{0<n<N}\lambda(n)\lambda(N-n)\right| < N-1$.
Here $n$ ranges over integers and $\lambda(n) = (-1)^{\Omega(n)}$ for positive $n$, where
$\Omega(n)$ counts prime factors with multiplicity.

Source: AimPL, *Sarnak's conjecture*, Section 5, Problem 5.1 (not read; unverified);
range from [A. P. Mangerel, *On a Goldbach-type problem for the Liouville function*, Int. Math.
Res. Not. IMRN 2024 (Theorem 1.2)][mangerel2024goldbach] (not read; unverified). -/
def liouvilleBinaryCorrelationCancels : Prop :=
  ∀ N : ℕ, 11 ≤ N →
    |∑ n ∈ Finset.Ioo 0 N, liouville n * liouville (N - n)| < (N : ℤ) - 1

private def ConstantProducts (N : ℕ) (c : ℤ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a + b = N → liouville a * liouville b = c

private lemma liouville_sq {n : ℕ} (hn : 0 < n) : liouville n * liouville n = 1 := by
  rw [liouville_apply hn.ne']
  rcases neg_one_pow_eq_or ℤ (cardFactors n) with h | h <;> rw [h] <;> norm_num

private lemma ConstantProducts.of_dvd {N d : ℕ} {c : ℤ} (h : ConstantProducts N c)
    (hN : 0 < N) (hd : d ∣ N) : ConstantProducts d c := by
  obtain ⟨r, rfl⟩ := hd
  have hr := Nat.pos_of_mul_pos_left hN
  intro a b ha hb hab
  have H := h (a * r) (b * r) (mul_pos ha hr) (mul_pos hb hr) (by rw [← add_mul, hab])
  rwa [liouville_apply_mul, liouville_apply_mul, mul_mul_mul_comm, liouville_sq hr, mul_one] at H

section Prime

variable {p : ℕ} [Fact p.Prime] {c : ℤ}

private lemma ConstantProducts.neg (h : ConstantProducts p c) (x : ZMod p) :
    liouville (-x).val = c * liouville x.val := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := ZMod.val_pos.mpr hx
  have he := h (p - x.val) x.val (Nat.sub_pos_of_lt x.val_lt) hx'
    (Nat.sub_add_cancel x.val_lt.le)
  rw [ZMod.neg_val, ite_eq_right hx, ← he, mul_assoc, liouville_sq hx', mul_one]

-- Put a small multiple of x close enough to zero that multiplying by a does not wrap,
-- after possibly negating. Primality excludes equality in Dirichlet's bound.
private lemma exists_short_multiple {a : ℕ} (ha : 1 < a) (hap : a < p) (x : ZMod p) :
    ∃ k : ℕ, 0 < k ∧ k < a ∧
      (a * ((k : ZMod p) * x).val < p ∨ a * (-((k : ZMod p) * x)).val < p) := by
  obtain ⟨k, hk, hka, h⟩ := Real.exists_nat_abs_mul_sub_round_le
    ((x.val : ℝ) / p) (n := a - 1) (by omega)
  generalize round (_ : ℝ) = j at h
  let z : ℤ := k * (x.val : ℤ) - j * p
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb : a * z.natAbs ≤ p := by
    rw [Nat.cast_sub ha.le, Nat.cast_one, sub_add_cancel, ← mul_div_assoc,
      div_sub' hp₀.ne', abs_div, abs_of_pos hp₀, div_le_div_iff₀ hp₀ ha₀,
      one_mul, mul_comm] at h
    have hz : (a : ℝ) * |(z : ℝ)| ≤ p := by simpa [z, mul_comm (j : ℝ)] using h
    have hz' : (a : ℤ) * |z| ≤ p := by exact_mod_cast hz
    rw [← Int.natCast_natAbs] at hz'
    exact_mod_cast hz'
  have hlt : a * z.natAbs < p := by
    refine lt_of_le_of_ne hb fun he => ?_
    have hd : a ∣ p := ⟨z.natAbs, he.symm⟩
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd a hd with he' | he' <;> omega
  have hzlt := lt_of_le_of_lt (Nat.le_mul_of_pos_left z.natAbs (by omega : 0 < a)) hlt
  have hc : (z : ZMod p) = k * x := by simp [z]
  refine ⟨k, hk, by omega, ?_⟩
  rcases Int.natAbs_eq z with hz | hz
  · left
    rw [← hc, hz, Int.cast_natCast, ZMod.val_natCast_of_lt hzlt]
    exact hlt
  · right
    rw [← hc, hz, Int.cast_neg, neg_neg, Int.cast_natCast, ZMod.val_natCast_of_lt hzlt]
    exact hlt

-- Induct on the multiplier. Multiplying both sides by λ(k) lets us use the induction
-- hypothesis twice and reduces the desired identity to the short multiple kx.
private lemma ConstantProducts.mul_mod (h : ConstantProducts p c) (a : ℕ) (hap : a < p)
    (x : ZMod p) : liouville ((a : ZMod p) * x).val = liouville a * liouville x.val := by
  induction a using Nat.strong_induction_on generalizing x with
  | ind a ih =>
    by_cases ha : 1 < a
    · obtain ⟨k, hk, hka, hs⟩ := exists_short_multiple ha hap x
      have short (y : ZMod p) (hy : a * y.val < p) :
          liouville ((a : ZMod p) * y).val = liouville a * liouville y.val := by
        rw [← liouville_apply_mul, ← ZMod.val_natCast_of_lt hy, Nat.cast_mul, ZMod.natCast_zmod_val]
      let y := (k : ZMod p) * x
      have step : liouville ((a : ZMod p) * y).val = liouville a * liouville y.val := by
        rcases hs with hy | hy
        · exact short y hy
        calc
          _ = c * liouville ((a : ZMod p) * -y).val := by rw [← h.neg, mul_neg, neg_neg]
          _ = _ := by rw [short _ hy, mul_left_comm, ← h.neg, neg_neg]
      have ihk := ih k hka (hka.trans hap)
      apply mul_left_cancel₀ (liouville_ne_zero hk.ne')
      rw [← ihk, mul_left_comm, step, ihk, mul_left_comm]
    · have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp [liouville_apply_one]

-- For p ≡ 1 (mod 4), use a prime factor of p - 4. For p ≡ 3 (mod 4), use a prime
-- factor of (p + 1) / 4: the sign in reciprocity cancels the symbol of -1.
private lemma exists_smaller_prime_square (hp : 7 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ IsSquare (q : ZMod p) := by
  have hp₂ : p ≠ 2 := by omega
  have hodd := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp₂
  by_cases hp₄ : p % 4 = 1
  · obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show p - 4 ≠ 1 by omega)
    let : Fact q.Prime := ⟨hq⟩
    have hle := Nat.le_of_dvd (show 0 < p - 4 by omega) hd
    have hq₂ : q ≠ 2 := by rintro rfl; omega
    refine ⟨q, hq, by omega, (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp₄ hq₂).mpr ?_⟩
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (by omega : 4 ≤ p), sub_eq_zero] at he
    rw [he]
    exact ⟨2, by norm_num⟩
  · have hp₃ : p % 4 = 3 := by omega
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show (p + 1) / 4 ≠ 1 by omega)
    let : Fact q.Prime := ⟨hq⟩
    have hle := Nat.le_of_dvd (show 0 < (p + 1) / 4 by omega) hd
    refine ⟨q, hq, by omega, ?_⟩
    by_cases hq₂ : q = 2
    · subst q
      rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hp₂]
      omega
    have hd' : q ∣ p + 1 := by
      convert dvd_mul_of_dvd_right hd 4 using 1
      omega
    have he : (p : ZMod q) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd'
    have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr hq₂
    by_cases hq₄ : q % 4 = 1
    · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq₄ hp₂, he,
        ZMod.exists_sq_eq_neg_one_iff]
      omega
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp₃ (by omega) (by omega), he,
        ZMod.exists_sq_eq_neg_one_iff]
      omega

private lemma ConstantProducts.prime_lt_seven (h : ConstantProducts p c) : p < 7 := by
  by_contra! hp
  obtain ⟨q, hq, hqp, x, hx⟩ := exists_smaller_prime_square hp
  have he := h.mul_mod x.val x.val_lt x
  rw [ZMod.natCast_zmod_val, ← hx, ZMod.val_natCast_of_lt hqp, liouville_apply hq.ne_zero,
    cardFactors_apply_prime hq, pow_one] at he
  nlinarith [sq_nonneg (liouville x.val)]

end Prime

private lemma ConstantProducts.le_ten {N : ℕ} {c : ℤ} (h : ConstantProducts N c)
    (hN : 0 < N) : N ≤ 10 := by
  have primeVal (q : ℕ) (hq : q.Prime) : liouville q = -1 := by
    rw [liouville_apply hq.ne_zero, cardFactors_apply_prime hq, pow_one]
  have h₂ := primeVal 2 Nat.prime_two
  have h₃ := primeVal 3 Nat.prime_three
  have small (p : ℕ) (hp : p.Prime) (hd : p ∣ N) :
      (p = 2 ∨ p = 5) ∧ c = 1 ∨ p = 3 ∧ c = -1 := by
    have H := h.of_dvd hN hd
    let : Fact p.Prime := ⟨hp⟩
    have hlt := H.prime_lt_seven
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have := hp.two_le
      have := hp.mod_two_eq_one_iff_ne_two
      omega
    rcases hcases with rfl | rfl | rfl
    · simpa [liouville_apply_one, eq_comm] using H 1 1 (by decide) (by decide) rfl
    · simpa [liouville_apply_one, h₂, eq_comm] using H 1 2 (by decide) (by decide) rfl
    · simpa [h₂, h₃, eq_comm] using H 2 3 (by decide) (by decide) rfl
  have hsq : Squarefree N := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have H := h.of_dvd hN hd
    rcases small p hp (dvd_trans (dvd_mul_right p p) hd) with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [liouville_apply_one, h₃] using H 1 3 (by decide) (by decide) rfl
    · have he := H 3 (2 * 11) (by decide) (by decide) rfl
      rw [liouville_apply_mul, h₂, h₃, primeVal 11 (by decide)] at he
      norm_num at he
    · simpa [h₂, primeVal 7 (by decide)] using H 2 7 (by decide) (by decide) rfl
  let s : Finset ℕ := if c = 1 then {2, 5} else {3}
  have hsub : N.primeFactors ⊆ s := by
    intro p hp
    rcases small p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) with
      ⟨hp', hc⟩ | ⟨hp', hc⟩ <;> simp [s, hc, hp']
  have hd := prod_dvd_prod_of_subset _ _ (fun p => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hd
  dsimp [s] at hd
  split at hd <;> norm_num at hd
  · exact Nat.le_of_dvd (by decide) hd
  · exact (Nat.le_of_dvd (by decide) hd).trans (by decide)

/-- **Cancellation in the binary Liouville correlation.** For every natural number $N \ge 11$,
$\left|\sum_{0<n<N}\lambda(n)\lambda(N-n)\right| < N-1$, so the terms do not all have the
same sign. Here $n$ ranges over integers and $\lambda(n) = (-1)^{\Omega(n)}$ for positive $n$,
where $\Omega(n)$ counts prime factors with multiplicity.

Source: AimPL, *Sarnak's conjecture*, Section 5, Problem 5.1 (not read; unverified);
resolution by [A. P. Mangerel, *On a Goldbach-type problem for the Liouville function*, Int.
Math. Res. Not. IMRN 2024 (Theorem 1.2)][mangerel2024goldbach] (not read; unverified). -/
theorem liouvilleBinaryCorrelationCancels_holds : liouvilleBinaryCorrelationCancels := by
  intro N hN
  let f (n : ℕ) := liouville n * liouville (N - n)
  have bounds (n : ℕ) (hn : n ∈ Ioo 0 N) : -1 ≤ f n ∧ f n ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hn
    have hpos := mul_pos h₁ (Nat.sub_pos_of_lt h₂)
    unfold f
    rw [← liouville_apply_mul, liouville_apply hpos.ne']
    rcases neg_one_pow_eq_or ℤ (cardFactors (n * (N - n))) with h | h <;> omega
  have varies (c : ℤ) : ∃ n ∈ Ioo 0 N, f n ≠ c := by
    by_contra! he
    have H : ConstantProducts N c := by
      intro a b ha hb hab
      have hh := he a (mem_Ioo.mpr ⟨ha, by omega⟩)
      simpa only [f, show N - a = b by omega] using hh
    exact (H.le_ten (by omega)).not_gt hN
  have hcard : (∑ _ ∈ Ioo 0 N, (1 : ℤ)) = (N : ℤ) - 1 := by
    simp [Nat.card_Ioo, Nat.cast_sub (by omega : 1 ≤ N)]
  change |∑ n ∈ Ioo 0 N, f n| < (N : ℤ) - 1
  rw [← hcard, abs_lt, ← sum_neg_distrib]
  constructor
  · obtain ⟨n, hn, hne⟩ := varies (-1)
    exact sum_lt_sum (fun i hi => (bounds i hi).1) ⟨n, hn, lt_of_le_of_ne (bounds n hn).1 hne.symm⟩
  · obtain ⟨n, hn, hne⟩ := varies 1
    exact sum_lt_sum (fun i hi => (bounds i hi).2) ⟨n, hn, lt_of_le_of_ne (bounds n hn).2 hne⟩

end MathlibExt.NumberTheory.LiouvilleBinaryCorrelationAIMAnalyticNumberTheoryProblem34Wanted
