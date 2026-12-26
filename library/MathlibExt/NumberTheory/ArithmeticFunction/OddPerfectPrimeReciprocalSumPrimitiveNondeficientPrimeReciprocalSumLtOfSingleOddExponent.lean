/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.PrimitiveNondeficient
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.Analysis.SpecialFunctions.Exp.Zelinsky
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime reciprocal sums of primitive non-deficient numbers with one odd exponent

For a primitive non-deficient number with least prime factor at least 11, one odd
factorization exponent, and all other exponents even, the prime reciprocal sum is
strictly below `log 2 - 11 / (50 * minFac²)` when twice the least prime factor is at
most the distinguished prime plus two. The proof reduces an even exponent to
construct a proper divisor and applies quadratic logarithmic estimates to its
prime-power abundancies.

## References

* Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd Perfect or Odd
  Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59 (arXiv:2402.14234v5),
  Proposition 4.
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MetaMathlibExt

private theorem prime_pow_abundancy_le (p a : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    (p ^ a).abundancyIndex ≤ (11 : ℚ) / 10 := by
  have hpq : (11 : ℚ) ≤ p := by exact_mod_cast h11
  rw [Nat.abundancyIndex_prime_pow_eq p a hp]
  have hbase : (p : ℚ) / (p - 1) ≤ 11 / 10 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  exact (mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith))
    (sub_le_self _ (by positivity))).trans hbase
private theorem five_le_card (n : ℕ) (hn : IsNondeficient n) (h11 : 11 ≤ n.minFac) :
    5 ≤ n.primeFactors.card := by
  have hcop : (n.primeFactors : Set ℕ).Pairwise
      (Function.onFun Nat.Coprime (fun p => p ^ n.factorization p)) := by
    intro p hp q hq hpq
    exact Nat.pairwise_coprime_pow_primeFactors_factorization
      (fun h : (⟨p, hp⟩ : n.primeFactors) = ⟨q, hq⟩ => hpq (congrArg Subtype.val h))
  have htwo : (2 : ℚ) ≤ n.abundancyIndex := by
    rw [Nat.abundancyIndex, le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn.1)]
    exact_mod_cast hn.2
  have hprod : n.abundancyIndex =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p).abundancyIndex := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.1]
    exact Nat.abundancyIndex_prod _ _ hcop
  have hb : (∏ p ∈ n.primeFactors, (p ^ n.factorization p).abundancyIndex) ≤
      (11 / 10 : ℚ) ^ n.primeFactors.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun p _ => by unfold Nat.abundancyIndex; positivity)
    intro p hp
    exact
      prime_pow_abundancy_le p _ (Nat.prime_of_mem_primeFactors hp)
        (h11.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
          (Nat.dvd_of_mem_primeFactors hp)))
  by_contra hc
  have hc4 : n.primeFactors.card ≤ 4 := by omega
  have hpow : ((11 : ℚ) / 10) ^ n.primeFactors.card ≤ (11 / 10) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hc4
  rw [hprod] at htwo
  norm_num at hpow
  linarith
private theorem log_one_add_lower (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  have hrat : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hx (sq_nonneg x)]
  exact hrat.trans (Real.le_log_one_add_of_nonneg hx)
private theorem small_prime_power (p : ℕ) (hp : p.Prime) (b : Bool) :
    ((p ^ (if b then 1 else 2)).abundancyIndex : ℝ) =
      1 + 1 / (p : ℝ) + if b then 0 else (1 / (p : ℝ)) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have h : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hq : (p ^ (if b then 1 else 2)).abundancyIndex =
      1 + 1 / (p : ℚ) + if b then 0 else (1 / (p : ℚ)) ^ 2 := by
    rw [Nat.abundancyIndex_prime_pow_eq p _ hp]
    cases b <;> norm_num <;> field_simp <;> ring
  have hc := congrArg (fun q : ℚ => (q : ℝ)) hq
  cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, Rat.cast_add, Rat.cast_one,
    Rat.cast_zero, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using hc

private theorem truncated_abundancy_lt_two (n t r : ℕ) (hn : IsPrimitiveNondeficient n)
    (hr : r ∈ n.primeFactors) (hrt : r ≠ t) (htodd : Odd (n.factorization t))
    (heven : ∀ p ∈ n.primeFactors, p ≠ t → Even (n.factorization p)) :
    (∏ p ∈ n.primeFactors,
      (1 + 1 / (p : ℝ) + if p = t ∨ p = r then 0 else (1 / (p : ℝ)) ^ 2)) < 2 := by
  classical
  let b (p : ℕ) : Bool := decide (p = t ∨ p = r)
  let f (p : ℕ) : ℕ := p ^ (if b p then 1 else 2)
  let m := ∏ p ∈ n.primeFactors, f p
  have hn0 := hn.1.1
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hfpos : ∀ p ∈ n.primeFactors, 0 < f p := by
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hfe : ∀ p ∈ n.primeFactors,
      (if b p then 1 else 2) ≤ n.factorization p := by
    intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    by_cases hb : p = t ∨ p = r
    · simp only [b, hb, decide_true, ↓reduceIte]
      by_cases hpt : p = t
      · subst p
        obtain ⟨k, hk⟩ := htodd
        omega
      · omega
    · have he := heven p hp (fun h => hb (Or.inl h))
      obtain ⟨k, hk⟩ := he
      simp only [b, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  have hmdvd : m ∣ n := by
    rw [Nat.prod_primeFactors_pow_factorization hn0]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => pow_dvd_pow p (hfe p hp))
  have hmr : m.factorization r = 1 := by
    change (n.primeFactors.prod f).factorization r = 1
    rw [Nat.factorization_prod_apply (fun p hp => (hfpos p hp).ne')]
    have heq : ∀ p ∈ n.primeFactors, (f p).factorization r = if p = r then 1 else 0 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      by_cases hpr : p = r
      · subst p
        simp [f, b, hpp.factorization]
      · dsimp only [f]
        rw [Nat.factorization_pow, hpp.factorization]
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
          hpr, Ne.symm hpr, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl heq]
    simp [hr]
  have hrex : 2 ≤ n.factorization r := by
    have hpos := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hr)
    obtain ⟨k, hk⟩ := heven r hr hrt
    omega
  have hmne : m ≠ n := by
    intro h
    rw [h] at hmr
    omega
  have hmlt : m < n := lt_of_le_of_ne (Nat.le_of_dvd hnpos hmdvd) hmne
  have hmpos : 0 < m := Finset.prod_pos hfpos
  have hmdef := hn.2 m (Nat.mem_divisors.mpr ⟨hmdvd, hn0⟩) hmlt
  have hmab : m.abundancyIndex < 2 := by
    rw [Nat.abundancyIndex, div_lt_iff₀ (by exact_mod_cast hmpos)]
    exact_mod_cast hmdef
  have hcop : (n.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime f) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hprod : (m.abundancyIndex : ℝ) = ∏ p ∈ n.primeFactors,
      (1 + 1 / (p : ℝ) + if p = t ∨ p = r then 0 else (1 / (p : ℝ)) ^ 2) := by
    change ((n.primeFactors.prod f).abundancyIndex : ℝ) = _
    rw [Nat.abundancyIndex_prod _ _ hcop, Rat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    simpa only [f, b, decide_eq_true_eq] using
      small_prime_power p (Nat.prime_of_mem_primeFactors hp) (b p)
  rw [← hprod]
  exact_mod_cast hmab

private theorem reciprocal_log_bound (s : Finset ℕ) (t r : ℕ) (ht : t ∈ s) (hr : r ∈ s)
    (hrt : r ≠ t) (h11 : ∀ p ∈ s, 11 ≤ p)
    (hprod : (∏ p ∈ s,
      (1 + 1 / (p : ℝ) + if p = t ∨ p = r then 0 else (1 / (p : ℝ)) ^ 2)) < 2) :
    ∑ p ∈ s, (1 : ℝ) / p < Real.log 2 -
      2 / 5 * ∑ p ∈ (s.erase t).erase r, (1 / (p : ℝ)) ^ 2 +
      (1 / (t : ℝ)) ^ 2 / 2 + (1 / (r : ℝ)) ^ 2 / 2 := by
  classical
  let F (p : ℕ) : ℝ := 1 + 1 / (p : ℝ) +
    if p = t ∨ p = r then 0 else (1 / (p : ℝ)) ^ 2
  have hFpos : ∀ p ∈ s, 0 < F p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := h11 p hp; omega : 0 < p)
    dsimp [F]
    split <;> positivity
  have hlog : ∑ p ∈ s, Real.log (F p) < Real.log 2 := by
    rw [← Real.log_prod (fun p hp => (hFpos p hp).ne')]
    exact Real.log_lt_log (Finset.prod_pos hFpos) hprod
  have hrtmem : r ∈ s.erase t := Finset.mem_erase.mpr ⟨hrt, hr⟩
  rw [← Finset.sum_erase_add _ _ ht, ← Finset.sum_erase_add _ _ hrtmem] at hlog
  have htlog := log_one_add_lower (1 / (t : ℝ)) (by positivity)
  have hrlog := log_one_add_lower (1 / (r : ℝ)) (by positivity)
  have hsum : ∑ p ∈ (s.erase t).erase r,
      (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2 / 5) ≤
      ∑ p ∈ (s.erase t).erase r, Real.log (F p) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpr, hps⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpt, hps⟩ := Finset.mem_erase.mp hps
    have hp11 : (11 : ℝ) ≤ p := by exact_mod_cast h11 p hps
    have hp0 : (0 : ℝ) < p := by linarith
    have hbound : (1 : ℝ) / p ≤ 1 / 11 := by
      exact one_div_le_one_div_of_le (by norm_num) hp11
    have he := (exp_add_two_fifths_sq_le_one_add_add_sq (1 / (p : ℝ))
      (by positivity) hbound).1
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    simpa only [F, hpt, hpr, or_self, ↓reduceIte] using hl
  simp only [F, true_or, or_true, ↓reduceIte, add_zero] at hlog
  rw [Finset.sum_add_distrib] at hsum
  simp only [← Finset.sum_div, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_erase_add _ _ ht, ← Finset.sum_erase_add _ _ hrtmem]
  linarith

/-- **Upper bound on the prime reciprocal sum of a primitive non-deficient number with one odd
exponent.** Let $n$ be a primitive non-deficient number with least prime factor $p_1 \ge 11$,
and let $t$ be a prime factor of $n$ such that the exponent of $t$ in $n$ is odd and the exponent
of every other prime factor of $n$ is even. Suppose $2 p_1 \le t + 2$, and let
$T(n) = \sum_{p \mid n} 1/p$, the sum over the primes $p$ dividing $n$. Then
$T(n) < \log 2 - \frac{11}{50 p_1^2}$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 4 (`integers-2025-A59-prop-4`). -/
public theorem primitiveNondeficient_primeReciprocalSum_lt_of_single_odd_exponent
    (n t : ℕ) (hn : IsPrimitiveNondeficient n) (ht : t ∈ n.primeFactors)
    (htodd : Odd (n.factorization t))
    (heven : ∀ p ∈ n.primeFactors, p ≠ t → Even (n.factorization p))
    (h11 : 11 ≤ n.minFac) (hpt : 2 * n.minFac ≤ t + 2) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < Real.log 2 - 11 / (50 * (n.minFac : ℝ) ^ 2) := by
  classical
  have hn1 : n ≠ 1 := by
    intro h
    simp [h] at h11
  have hp : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn.1.1⟩
  have htp : t ≠ n.minFac := by
    intro h
    omega
  have hmin : ∀ p ∈ n.primeFactors, n.minFac ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp)
  have hall : ∀ p ∈ n.primeFactors, 11 ≤ p := fun p hp => h11.trans (hmin p hp)
  have hc := five_le_card n hn.1 h11
  let A := (n.primeFactors.erase t).erase n.minFac
  have hpmem : n.minFac ∈ n.primeFactors.erase t :=
    Finset.mem_erase.mpr ⟨htp.symm, hp⟩
  have hcA : 3 ≤ A.card := by
    dsimp [A]
    rw [Finset.card_erase_of_mem hpmem, Finset.card_erase_of_mem ht]
    omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let r := A.max' hA
  have hrA : r ∈ A := Finset.max'_mem A hA
  obtain ⟨hrp, hrtmem⟩ := Finset.mem_erase.mp hrA
  obtain ⟨hrt, hr⟩ := Finset.mem_erase.mp hrtmem
  let U := (n.primeFactors.erase t).erase r
  let V := U.erase n.minFac
  have hpU : n.minFac ∈ U := Finset.mem_erase.mpr ⟨hrp.symm, hpmem⟩
  have hcV : 2 ≤ V.card := by
    dsimp [V, U]
    rw [Finset.card_erase_of_mem hpU, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hrt, hr⟩), Finset.card_erase_of_mem ht]
    omega
  have hp0 : (0 : ℝ) < n.minFac := by exact_mod_cast (by omega : 0 < n.minFac)
  have hr0 : (0 : ℝ) < r := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
  have ht0 : (0 : ℝ) < t := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ht).pos
  have hV : ∀ q ∈ V, (1 / (r : ℝ)) ^ 2 ≤ (1 / (q : ℝ)) ^ 2 := by
    intro q hq
    obtain ⟨hqp, hqU⟩ := Finset.mem_erase.mp hq
    obtain ⟨_, hqt⟩ := Finset.mem_erase.mp hqU
    have hqA : q ∈ A := Finset.mem_erase.mpr ⟨hqp, hqt⟩
    have hqr : (q : ℝ) ≤ r := by exact_mod_cast Finset.le_max' A q hqA
    have hqpos : (0 : ℝ) < q := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqt)).pos
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (one_div_le_one_div_of_le hqpos hqr)
  have hsumV := Finset.card_nsmul_le_sum V (fun q => (1 / (q : ℝ)) ^ 2)
    ((1 / (r : ℝ)) ^ 2) hV
  rw [nsmul_eq_mul] at hsumV
  have hcVR : (2 : ℝ) ≤ V.card := by exact_mod_cast hcV
  have hsumU : (1 / (n.minFac : ℝ)) ^ 2 + 2 * (1 / (r : ℝ)) ^ 2 ≤
      ∑ q ∈ U, (1 / (q : ℝ)) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ hpU]
    change _ ≤ (∑ q ∈ V, (1 / (q : ℝ)) ^ 2) + _
    nlinarith [mul_nonneg (sub_nonneg.mpr hcVR) (sq_nonneg (1 / (r : ℝ)))]
  have hratio : 5 * (n.minFac : ℝ) ≤ 3 * t := by
    have hnat : 5 * n.minFac ≤ 3 * t := by omega
    exact_mod_cast hnat
  have hinv : (1 / (t : ℝ)) ^ 2 / 2 ≤ 9 / 50 * (1 / (n.minFac : ℝ)) ^ 2 := by
    have hle : (1 : ℝ) / t ≤ 3 / 5 * (1 / (n.minFac : ℝ)) := by
      rw [show (3 : ℝ) / 5 * (1 / (n.minFac : ℝ)) =
        (3 / 5) / (n.minFac : ℝ) by ring]
      apply (div_le_div_iff₀ ht0 hp0).mpr
      linarith
    have hs := (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
    nlinarith
  have hprod := truncated_abundancy_lt_two n t r hn hr hrt htodd heven
  have hlog := reciprocal_log_bound n.primeFactors t r ht hr hrt hall hprod
  have hcoeff : 11 / (50 * (n.minFac : ℝ) ^ 2) =
      11 / 50 * (1 / (n.minFac : ℝ)) ^ 2 := by field_simp
  rw [hcoeff]
  dsimp only [U] at hsumU
  nlinarith [sq_nonneg (1 / (r : ℝ))]

end MetaMathlibExt
