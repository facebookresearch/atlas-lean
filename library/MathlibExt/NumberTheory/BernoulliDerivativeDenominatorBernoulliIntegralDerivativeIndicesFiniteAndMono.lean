/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import MathlibExt.NumberTheory.Bernoulli.DifferenceDenominatorLCM
public import MathlibExt.NumberTheory.Bernoulli.IntegralDerivativeSmallIndices
public import MathlibExt.NumberTheory.Bernoulli.KellnerSondowBernoulliDenominator
public import MathlibExt.NumberTheory.Bernoulli.OddRadical
public import MathlibExt.NumberTheory.Bernoulli.PolynomialDenominatorRadical
public import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff
public import MathlibExt.NumberTheory.Bernoulli.KellnerDerivativeImplications

import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.TotientSqrtLowerBound
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshShortInterval
import MathlibExt.NumberTheory.PrimeNumberTheorem

/-!
# Integral derivatives of Bernoulli polynomials

`MetaMathlibExt.bernoulliIntegralDerivativeIndices_finite_and_mono` shows that for each
positive order $k$, only finitely many positive indices $n$ give a derivative with integer
coefficients. Differentiating once more preserves integrality, so the sets increase with $k$.

For finiteness, put $m = n - k + 1$ and consider primes $p$ in a narrow interval just above
$\sqrt m$. For large $n$, integrality forces $m/p$ to lie within $10^{-12}$ of an integer.
On each short block, a rational approximation to the slope of $x \mapsto m/x$ then restricts
these primes to a small fraction of the reduced residue classes. The Brun–Titchmarsh bound
on each class gives an upper bound for the whole interval that contradicts the prime number
theorem for sufficiently large $m$.
-/

namespace MetaMathlibExt

open Polynomial Finset Filter

-- A divisor large enough to have many units, but with controlled ratio to its totient.
private lemma split_modulus {q : ℕ} (hq : 1000000 ≤ q) :
    ∃ d r : ℕ, q = d * r ∧ 0 < r ∧ 700 ≤ d.totient ∧ d ≤ 2000000 * d.totient ∧
      d.totient * r.totient ≤ q.totient := by
  classical
  let P (d : ℕ) := d ∣ q ∧ 1000000 ≤ d
  have hex : ∃ d, P d := ⟨q, dvd_rfl, hq⟩
  let d := Nat.find hex
  obtain ⟨hd, hlarge⟩ : P d := Nat.find_spec hex
  obtain ⟨r, hr⟩ := (show d ∣ q from hd)
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hr; omega
  have hphi (a b : ℕ) (ha : 0 < a) :
      a.totient * b.totient ≤ (a * b).totient := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left b ha)
    rw [← Nat.totient_gcd_mul_totient_mul, mul_comm _ (a.gcd b)]
    exact Nat.mul_le_mul_right _ (Nat.totient_le _)
  refine ⟨d, r, hr, hr0, ?_, ?_, by rw [hr]; exact hphi d r (by omega)⟩
  · have hs := sqrt_half_le_totient d
    rw [Real.sqrt_le_left (by positivity)] at hs
    by_contra! h
    have h₁ : (1000000 : ℝ) ≤ d := by exact_mod_cast hlarge
    have h₂ : (d.totient : ℝ) < 700 := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) d.totient]
  · obtain ⟨p, hp, e, he⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
    have he' : e < d := by nlinarith [hp.two_le]
    have hsmall : e < 1000000 := by
      by_contra! h
      exact Nat.find_min hex he' ⟨dvd_trans ⟨p, by rw [he, mul_comm]⟩ hd, h⟩
    have hle : p.totient ≤ d.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd ⟨e, he⟩)
    rw [Nat.totient_prime hp] at hle
    have := hp.two_le
    have h₂ : p ≤ 2 * d.totient := by omega
    nlinarith [Nat.mul_le_mul_left p hsmall.le]

-- An interval of length q / 10^10 meets few reduced residues. Project to the
-- smaller modulus r and count the lifts using their distance from the minimum.
private lemma few_units {q : ℕ} (hq : 1000000 ≤ q) (s : Finset ℕ)
    (hc : ∀ u ∈ s, u.Coprime q)
    (hs : ∀ u ∈ s, ∀ v ∈ s, 10000000000 * u ≤ 10000000000 * v + q) :
    500 * s.card ≤ q.totient := by
  obtain ⟨d, r, rfl, hr, hd, hratio, hprod⟩ := split_modulus hq
  obtain h | h := s.eq_empty_or_nonempty
  · simp [h]
  let v := s.min' h
  have hv : v ∈ s := s.min'_mem h
  let t := (range r).filter r.Coprime
  have ht : t.card = r.totient := (Nat.totient_eq_card_coprime _).symm
  let N := d / 10000000000 + 1
  have hinj : s.card ≤ (range N ×ˢ t).card := by
    apply card_le_card_of_injOn (fun u => ((u - v) / r, u % r))
    · intro u hu
      have hu' : v ≤ u := s.min'_le u hu
      have hh := hs u hu v hv
      have hb : 10000000000 * ((u - v) / r) ≤ d := by
        apply Nat.le_of_mul_le_mul_right _ hr
        rw [mul_assoc]
        exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (by
          rw [Nat.mul_sub]; omega)
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm]))),
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr), ?_⟩⟩
      change r.Coprime (u % r)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
      exact ((hc u hu).of_dvd_right (dvd_mul_left r d)).symm
    · intro u hu w hw he
      obtain ⟨hdiv, hmod⟩ := Prod.mk.inj he
      have hmod' : (u - v) % r = (w - v) % r := by
        apply Nat.ModEq.add_right_cancel' v
        rw [Nat.sub_add_cancel (s.min'_le u hu), Nat.sub_add_cancel (s.min'_le w hw)]
        exact hmod
      have heq := Nat.div_add_mod (u - v) r
      rw [hdiv, hmod', Nat.div_add_mod] at heq
      have hu' : v ≤ u := s.min'_le u hu
      have hw' : v ≤ w := s.min'_le w hw
      omega
  rw [card_product, card_range, ht] at hinj
  have hN : 500 * N ≤ d.totient := by unfold N; omega
  refine (Nat.mul_le_mul_left 500 hinj).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hN).trans hprod

private lemma progression_bound {b q z l : ℕ} (hq : 0 < q) (hz : 10 ≤ z)
    (hl : q.Coprime l) (s : Finset ℕ)
    (hs : ∀ p ∈ s, b < p ∧ p ≤ b + q * z ^ 4 ∧ p.Prime ∧ p ≡ l [MOD q]) :
    (s.card : ℝ) * q.totient * Real.log z ≤ 2 * (q : ℝ) * z ^ 4 := by
  let Y := q * z ^ 4
  have hsub : s ⊆ ((b + Y).primesLE.filter fun p => p ≡ l [MOD q]) \
      (b.primesLE.filter fun p => p ≡ l [MOD q]) := by
    intro p hp
    obtain ⟨h, h', hp', he⟩ := hs p hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h', hp'⟩, he⟩,
      fun hm => h.not_ge (Nat.mem_primesLE.mp (mem_filter.mp hm).1).1⟩
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (filter_subset_filter _ (Nat.primesLE_mono
    (Nat.le_add_right b Y)))] at hc
  have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hq' : (0 : ℝ) < q := by positivity
  have hu : (z : ℝ) ^ 2 = Real.sqrt ((Y : ℝ) / q) := by
    unfold Y
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hq'.ne',
      show (z : ℝ) ^ 4 = (z ^ 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hu' : (1 : ℝ) < (z : ℝ) ^ 2 := by nlinarith
  have ht := Nat.brun_titchmarsh_short_interval (Nat.le_add_left Y b) hl hq hz hu hu'
  rw [Nat.add_sub_cancel] at ht
  have hy : (0 : ℝ) < Y := by unfold Y; positivity
  have hlog := Real.log_pos hz'
  have huLog := Real.log_pos hu'
  have hc' : (s.card : ℝ) ≤
      ((Nat.primeCountingMod (b + Y) q l - Nat.primeCountingMod b q l : ℕ) : ℝ) := by
    exact_mod_cast hc
  have h := (mul_le_mul_of_nonneg_left hc'
    (show 0 ≤ (q.totient : ℝ) * Real.log ((z : ℝ) ^ 2) / Y by positivity)).trans ht
  have herr : (z : ℝ) ^ 2 / (4 * ((z : ℝ) ^ 2) ^ 2) ≤ 1 / Real.log z := by
    apply (div_le_div_iff₀ (by positivity) hlog).mpr
    have hzlog : Real.log z ≤ 4 * (z : ℝ) ^ 2 := by
      nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < z by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hzlog (sq_nonneg (z : ℝ))]
  have hmain := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right herr _) huLog.le)
  rw [show 2 * (q : ℝ) * z ^ 4 = 2 * Y by unfold Y; push_cast; ring]
  field_simp at hmain
  linarith

-- Above the square root, the shifted index has only two base-p digits.
-- Integrality forces their sum below p unless p divides the falling factorial.
-- With C = 10^14, the leading digit is at least (C - 4)w and p is at most (C + 4)w.
-- This leaves at most 8w for the units digit. A multiple of p in the falling factorial
-- is even closer to m, since the factors run from m to m + k - 1 and k ≤ w.
private lemma near_integer {k n m w p : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ∈ bernoulliIntegralDerivativeIndices k) (hm : m = n - k + 1)
    (hw : k ≤ w) (hp : p.Prime) (hl : 100000000000001 * w ≤ p)
    (hu : p ≤ 100000000000004 * w) (hm₁ : (100000000000000 * w) ^ 2 ≤ m)
    (hm₂ : m < (100000000000001 * w) ^ 2) :
    ∃ j : ℕ, |(m : ℝ) / p - j| ≤ 1 / 1000000000000 := by
  have hw' : 0 < w := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hclose : ∃ j : ℕ, m ≤ p * j + 10 * w ∧ p * j ≤ m + 10 * w := by
    by_cases hd : p ∣ n.descFactorial k
    · rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff] at hd
      obtain ⟨i, hi, j, hj⟩ := hd
      rw [mem_range] at hi
      exact ⟨j, by omega, by omega⟩
    have hsum : (p.digits m).sum < p := by
      by_contra! h
      have hden := ((bernoulli_higher_derivative_denominator k n hk hn.1).1 hkn).2.2
      rw [hn.2, ← hm] at hden
      have hmem : p ∈ (range (n + 1)).filter (fun r => r.Prime ∧ ¬ r ∣ n.descFactorial k ∧
          r ≤ (r.digits m).sum) := by
        have := h.trans (Nat.digit_sum_le p m)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hd, h⟩
      have hdiv := Finset.dvd_prod_of_mem (fun i : ℕ => i) hmem
      rw [← hden] at hdiv
      exact hp.not_dvd_one hdiv
    have hlo : 99999999999996 * w ≤ m / p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      exact (Nat.mul_le_mul_left _ hu).trans (by nlinarith)
    have hhi : m / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr
      (hm₂.trans_le (by nlinarith))
    rw [Nat.digits_of_two_le_of_pos hp.two_le (by omega),
      Nat.digits_of_lt _ _ (by omega) hhi, List.sum_cons, List.sum_singleton] at hsum
    have := Nat.mod_add_div m p
    exact ⟨m / p, by omega, by omega⟩
  obtain ⟨j, h₁, h₂⟩ := hclose
  have h₃ : (100000000000001 : ℝ) * w ≤ p := by exact_mod_cast hl
  have ha : (m : ℝ) ≤ p * (j : ℝ) + 10 * w := by exact_mod_cast h₁
  have hb : (p : ℝ) * j ≤ m + 10 * (w : ℝ) := by exact_mod_cast h₂
  refine ⟨j, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ hp']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hp']
    linarith

-- Approximate the slope of the reciprocal function on a short block.
-- Separating the slope from 1 rules out small denominators.
private lemma slope_approx {x : ℝ} (hl : 1 - 1 / 1000000000000 ≤ x)
    (hu : x ≤ 1 - 1 / 1000000000000000) {z : ℕ} (hz : 10 ≤ z) :
    ∃ a q : ℕ, a.Coprime q ∧ 1000000 ≤ q ∧ q ≤ 10000000000000000 * z ^ 4 ∧
      |(q : ℝ) * x - a| * z ^ 4 ≤ 1 / 1000000000000 := by
  let Q := 10000000000000000 * z ^ 4
  obtain ⟨t, ht, hQ⟩ := Real.exists_rat_abs_sub_le_and_den_le x
    (show 0 < Q by unfold Q; positivity)
  have hden : (1 : ℝ) ≤ t.den := by exact_mod_cast t.den_pos
  have hden' : (0 : ℝ) < t.den := by linarith
  have hmul : (t.den : ℝ) * (t : ℝ) = t.num := by exact_mod_cast t.den_mul_eq_num
  have he : |(t.den : ℝ) * x - t.num| * ((Q : ℝ) + 1) ≤ 1 := by
    rw [← hmul, ← mul_sub, abs_mul, abs_of_pos hden']
    rw [le_div_iff₀ (by positivity)] at ht
    linarith
  have hQ' : (Q : ℝ) = 10000000000000000 * (z : ℝ) ^ 4 := by unfold Q; push_cast; rfl
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hbig : (10000000000000000 : ℝ) ≤ Q + (1 : ℝ) := by
    linarith [one_le_pow₀ hz' (n := 4)]
  have herr := (mul_le_mul_of_nonneg_left hbig (abs_nonneg _)).trans he
  have hbound : |(t.den : ℝ) * x - t.num| ≤ 1 / 10000000000000000 := by linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp hbound
  have hn : 0 ≤ t.num := by
    have : (0 : ℝ) ≤ t.num := by nlinarith
    exact_mod_cast this
  have hn' : t.num < (t.den : ℤ) := by
    have : (t.num : ℝ) < t.den := by nlinarith
    exact_mod_cast this
  have ha : (t.num.natAbs : ℝ) = t.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
  refine ⟨t.num.natAbs, t.den, t.reduced, ?_, hQ, ?_⟩
  · have hgap : (t.num : ℝ) + 1 ≤ t.den := by exact_mod_cast (Int.add_one_le_of_lt hn')
    have : (1000000 : ℝ) ≤ t.den := by nlinarith
    exact_mod_cast this
  · rw [ha]
    rw [hQ'] at he
    linarith [abs_nonneg ((t.den : ℝ) * x - t.num)]

-- The tangent-line error for m / p at b is (m / b²) * (p - b)² / p.
-- Thus the integers a*p + q*j all lie in a single short interval.
private lemma linear_bound {m b p q a j z : ℝ}
    (hb : 0 < b) (hp : b ≤ p) (hq : 0 < q) (hm : 0 ≤ m) (hm' : m / b ^ 2 ≤ 1)
    (hblock : p - b ≤ q * z ^ 4) (hsmall : 1000000000000 * (p - b) ^ 2 ≤ p)
    (ha : |q * (m / b ^ 2) - a| * z ^ 4 ≤ 1 / 1000000000000)
    (hj : |m / p - j| ≤ 1 / 1000000000000) :
    |a * p + q * j - (a * b + q * (m / b))| ≤ q / 100000000000 := by
  have hp' := hb.trans_le hp
  have herr : m / p - m / b + (m / b ^ 2) * (p - b) =
      (m / b ^ 2) * (p - b) ^ 2 / p := by field_simp; ring
  have h₁ : 0 ≤ m / p - m / b + (m / b ^ 2) * (p - b) := by rw [herr]; positivity
  have h₂ : m / p - m / b + (m / b ^ 2) * (p - b) ≤ 1 / 1000000000000 := by
    rw [herr, div_le_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg (p - b)), hsmall]
  have h₃ : |(q * (m / b ^ 2) - a) * (p - b)| ≤ q / 1000000000000 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
    refine (mul_le_mul_of_nonneg_left hblock (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ha hq.le]
  obtain ⟨h₄, h₅⟩ := abs_le.mp h₃
  obtain ⟨h₆, h₇⟩ := abs_le.mp hj
  apply abs_le.mpr
  constructor <;> linarith only [h₄, h₅, hq, mul_nonneg hq.le h₁,
    mul_le_mul_of_nonneg_left h₂ hq.le, mul_le_mul_of_nonneg_left h₆ hq.le,
    mul_le_mul_of_nonneg_left h₇ hq.le]

-- Each value of a*p + q*j determines p modulo q. At most φ(q)/500 values occur,
-- and each contributes at most 2*q*z^4 / (φ(q) * log z) primes.
private lemma count_block {a b q z : ℕ} (ha : a.Coprime q) (hq : 1000000 ≤ q)
    (hz : 10 ≤ z) (hb : q ≤ b) (j : ℕ → ℕ) (c : ℝ)
    (hclose : ∀ p : ℕ, b < p → p ≤ b + q * z ^ 4 → p.Prime →
      |(a : ℝ) * p + q * (j p : ℝ) - c| ≤ q / (100000000000 : ℝ)) :
    250 * ((Nat.primeCounting (b + q * z ^ 4) : ℝ) - Nat.primeCounting b) *
      Real.log z ≤ (q : ℝ) * z ^ 4 := by
  let s := (b + q * z ^ 4).primesLE \ b.primesLE
  have hs (p : ℕ) (hp : p ∈ s) : b < p ∧ p ≤ b + q * z ^ 4 ∧ p.Prime := by
    obtain ⟨h, h'⟩ := mem_sdiff.mp hp
    have h'' := Nat.mem_primesLE.mp h
    exact ⟨lt_of_not_ge fun he => h' (Nat.mem_primesLE.mpr ⟨he, h''.2⟩), h''⟩
  have hc (p : ℕ) (hp : p ∈ s) : p.Coprime q :=
    (hs p hp).2.2.coprime_iff_not_dvd.mpr fun hd =>
      (hb.trans_lt (hs p hp).1).not_ge (Nat.le_of_dvd (by omega) hd)
  let f (p : ℕ) := a * p + q * j p
  have hf (p : ℕ) (hp : p ∈ s) : |(f p : ℝ) - c| ≤ q / (100000000000 : ℝ) := by
    obtain ⟨h₁, h₂, h₃⟩ := hs p hp
    simpa only [f, Nat.cast_add, Nat.cast_mul] using hclose p h₁ h₂ h₃
  have hcard : 500 * (s.image f).card ≤ q.totient := by
    apply few_units hq
    · intro u hu
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      exact (Nat.coprime_add_mul_left_left _ _ _).mpr (ha.mul_left (hc p hp))
    · intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
      have h : (10000000000 : ℝ) * f p ≤ 10000000000 * (f r : ℝ) + q := by
        linarith [(abs_le.mp (hf p hp)).2, (abs_le.mp (hf r hr)).1, Nat.cast_nonneg (α := ℝ) q]
      exact_mod_cast h
  have hsum : (s.card : ℝ) * q.totient * Real.log z ≤
      (s.image f).card * (2 * (q : ℝ) * z ^ 4) := by
    have heq : ∑ u ∈ s.image f, (s.filter fun p => f p = u).card = s.card := by
      rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun p hp => mem_image_of_mem _ hp)]
    rw [← heq, Nat.cast_sum, sum_mul, sum_mul, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hu
    apply progression_bound (b := b) (by omega) hz (hc l hl).symm
    intro p hp
    obtain ⟨h, he⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂, h₃⟩ := hs p h
    refine ⟨h₁, h₂, h₃, Nat.ModEq.cancel_left_of_coprime ha.symm ?_⟩
    have := congrArg (· % q) he
    simpa only [f, Nat.add_mul_mod_self_left, Nat.ModEq] using this
  have hcount : (s.card : ℝ) =
      (Nat.primeCounting (b + q * z ^ 4) : ℝ) - Nat.primeCounting b := by
    have hsub := Nat.primesLE_mono (Nat.le_add_right b (q * z ^ 4))
    rw [show s.card = _ from card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [← hcount]
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hcard' : (500 : ℝ) * (s.image f).card ≤ q.totient := by exact_mod_cast hcard
  apply le_of_mul_le_mul_left _ ht
  linarith only [hsum, mul_le_mul_of_nonneg_right hcard'
    (show 0 ≤ (q : ℝ) * z ^ 4 by positivity)]

private lemma next_block {m w z b : ℕ} (hz : 10000000000000000 ≤ z) (hw : z ^ 24 ≤ w)
    (hm₁ : (100000000000000 * w) ^ 2 ≤ m) (hm₂ : m < (100000000000001 * w) ^ 2)
    (hb₁ : 100000000000002 * w ≤ b) (hb₂ : b ≤ 100000000000003 * w)
    (hnear : ∀ p : ℕ, b < p → p ≤ b + w → p.Prime →
      ∃ j : ℕ, |(m : ℝ) / p - j| ≤ 1 / 1000000000000) :
    ∃ y : ℕ, 0 < y ∧ y ≤ w ∧
      250 * ((Nat.primeCounting (b + y) : ℝ) - Nat.primeCounting b) * Real.log z ≤ y := by
  have hz0 : 0 < z := by omega
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hm : (100000000000000 * (w : ℝ)) ^ 2 ≤ m := by exact_mod_cast hm₁
  have hm' : (m : ℝ) < (100000000000001 * (w : ℝ)) ^ 2 := by exact_mod_cast hm₂
  have hlo : 100000000000002 * (w : ℝ) ≤ b := by exact_mod_cast hb₁
  have hhi : (b : ℝ) ≤ 100000000000003 * (w : ℝ) := by exact_mod_cast hb₂
  have hl : 1 - 1 / 1000000000000 ≤ (m : ℝ) / b ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hm, pow_le_pow_left₀ hb.le hhi 2, sq_nonneg (w : ℝ)]
  have hu : (m : ℝ) / b ^ 2 ≤ 1 - 1 / 1000000000000000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hm', pow_le_pow_left₀ (by positivity) hlo 2, sq_nonneg (w : ℝ)]
  obtain ⟨a, q, ha, hq, hq', herr⟩ := slope_approx hl hu (show 10 ≤ z by omega)
  have hy : q * z ^ 4 ≤ z ^ 9 := calc
    _ ≤ z * z ^ 4 * z ^ 4 := Nat.mul_le_mul_right _ (hq'.trans (Nat.mul_le_mul_right _ hz))
    _ = _ := by ring
  have hy' := hy.trans ((Nat.pow_le_pow_right hz0 (by decide : 9 ≤ 24)).trans hw)
  have hqb : q ≤ b := by
    have := Nat.le_mul_of_pos_right q (show 0 < z ^ 4 by positivity)
    omega
  refine ⟨q * z ^ 4, by positivity, hy', ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  choose! j hj using hnear
  apply count_block ha hq (by omega) hqb j ((a : ℝ) * b + q * ((m : ℝ) / b))
  intro p hbp hp hpr
  have hsq : 1000000000000 * (p - b) ^ 2 ≤ p := calc
    _ ≤ z * (z ^ 9) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = z ^ 19 := by ring
    _ ≤ w := (Nat.pow_le_pow_right hz0 (by decide : 19 ≤ 24)).trans hw
    _ ≤ p := by omega
  have hpb : (b : ℝ) ≤ p := by exact_mod_cast hbp.le
  refine linear_bound hb hpb (by positivity) (by positivity) (by linarith only [hu]) ?_ ?_ herr
    (hj p hbp (by omega) hpr)
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast hp
  · rw [← Nat.cast_sub hbp.le]
    exact_mod_cast hsq

-- Sum the estimates without needing equal block lengths. The quantity F strictly
-- increases across any available block, so its maximum must be past the last start.
private lemma combine_blocks {A B w : ℕ} {L : ℝ} (hAB : A ≤ B) (hlen : B ≤ A + w)
    (hL : 0 ≤ L) (step : ∀ b, A ≤ b → b ≤ B → ∃ y : ℕ, 0 < y ∧ y ≤ w ∧
      250 * ((Nat.primeCounting (b + y) : ℝ) - Nat.primeCounting b) * L ≤ y) :
    200 * ((Nat.primeCounting B : ℝ) - Nat.primeCounting A) * L ≤ 2 * w := by
  let F (b : ℕ) : ℝ := b - 200 * (Nat.primeCounting b : ℝ) * L
  have hA : A ∈ Icc A (B + w) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨b, hb, hmax⟩ := (Icc A (B + w)).exists_max_image F ⟨A, hA⟩
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hb
  have hB : B ≤ b := by
    by_contra! h
    obtain ⟨y, hy, hyw, hcount⟩ := step b hlo h.le
    have hF := hmax (b + y) (mem_Icc.mpr ⟨by omega, by omega⟩)
    simp only [F, Nat.cast_add] at hF
    linarith only [hF, hcount, Nat.cast_pos (α := ℝ) |>.mpr hy]
  have hle : (b : ℝ) ≤ A + 2 * (w : ℝ) := by exact_mod_cast (show b ≤ A + 2 * w by omega)
  have hmono : (Nat.primeCounting B : ℝ) ≤ Nat.primeCounting b :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting hB)
  have hF := hmax A hA
  unfold F at hF
  linarith only [hF, hle, mul_le_mul_of_nonneg_right hmono hL]

-- Use the same logarithm at both endpoints of the interval.
private lemma scaled_prime_count (c : ℕ) (hc : 0 < c) :
    Tendsto (fun w : ℕ => (Nat.primeCounting (c * w) : ℝ) * Real.log w / w)
      atTop (nhds (c : ℝ)) := by
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) / Real.log n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    exact div_ne_zero (by positivity) (Real.log_pos hn').ne'
  have hcw : Tendsto (fun w : ℕ => c * w) atTop atTop :=
    tendsto_atTop_mono (fun w => Nat.le_mul_of_pos_left w hc) tendsto_id
  have hpnt := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  have hpi := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp hpnt).comp hcw
  have hlog : Tendsto (fun w : ℕ => Real.log c / Real.log w) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := (hpi.mul_const (c : ℝ)).div (hlog.add_const 1) (by norm_num)
  rw [one_mul, zero_add, div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with w hw
  have hw' : (1 : ℝ) < w := by exact_mod_cast hw
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hwlog := Real.log_pos hw'
  have hsum := add_pos_of_nonneg_of_pos (Real.log_nonneg hc') hwlog
  change (Nat.primeCounting (c * w) : ℝ) / (↑(c * w) / Real.log ↑(c * w)) * c /
      (Real.log c / Real.log w + 1) = _
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    show Real.log c / Real.log w + 1 = (Real.log c + Real.log w) / Real.log w by field_simp]
  field_simp

private lemma interval_lower_bound :
    ∀ᶠ w : ℕ in atTop, (w : ℝ) < 2 * ((Nat.primeCounting (100000000000003 * w) : ℝ) -
      Nat.primeCounting (100000000000002 * w)) * Real.log w := by
  have ht := (scaled_prime_count 100000000000003 (by decide)).sub
    (scaled_prime_count 100000000000002 (by decide))
  have hlt : (1 : ℝ) / 2 < (↑(100000000000003 : ℕ) : ℝ) - ↑(100000000000002 : ℕ) := by
    norm_num
  filter_upwards [ht.eventually (Ioi_mem_nhds hlt), eventually_gt_atTop 0] with w hw hw0
  change (1 : ℝ) / 2 <
    (Nat.primeCounting (100000000000003 * w) : ℝ) * Real.log w / w -
    (Nat.primeCounting (100000000000002 * w) : ℝ) * Real.log w / w at hw
  rw [← sub_div, lt_div_iff₀ (by positivity)] at hw
  linarith only [hw]

-- With z the integer 24th root of w, the local estimates hold on blocks of
-- length at most w, while log z still dominates a fixed multiple of log w.
private lemma interval_upper_bound {k n m w : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ∈ bernoulliIntegralDerivativeIndices k) (hm : m = n - k + 1)
    (hkw : k ≤ w) (hw : 10000000000000000 ^ 24 ≤ w)
    (hm₁ : (100000000000000 * w) ^ 2 ≤ m) (hm₂ : m < (100000000000001 * w) ^ 2) :
    2 * ((Nat.primeCounting (100000000000003 * w) : ℝ) -
      Nat.primeCounting (100000000000002 * w)) * Real.log w ≤ w := by
  let z := Nat.nthRoot 24 w
  have hlow : z ^ 24 ≤ w := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hhigh : w < (z + 1) ^ 24 := Nat.lt_pow_nthRoot_add_one (by decide) w
  have hz : 10000000000000000 ≤ z := by
    by_contra! h
    exact hhigh.not_ge ((Nat.pow_le_pow_left (show z + 1 ≤ 10000000000000000 from h) 24).trans hw)
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hlog' : Real.log w ≤ 48 * Real.log z := by
    have hwz : w ≤ z ^ 48 := calc
      _ ≤ (z + 1) ^ 24 := hhigh.le
      _ ≤ (z ^ 2) ^ 24 := Nat.pow_le_pow_left (by nlinarith) _
      _ = _ := by rw [← pow_mul]
    have hw0 : 0 < w := by omega
    have h := Real.log_le_log (show (0 : ℝ) < w by positivity)
      (show (w : ℝ) ≤ (z : ℝ) ^ 48 by exact_mod_cast hwz)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hab : 100000000000002 * w ≤ 100000000000003 * w := by omega
  have hcount := combine_blocks (w := w) hab (by omega) hlog (by
    intro b hlo hhi
    apply next_block hz hlow hm₁ hm₂ hlo hhi
    intro p hbp hpw hp
    exact near_integer hk hkn hn hm hkw hp (by omega) (by omega) hm₁ hm₂)
  have hdiff : (0 : ℝ) ≤ (Nat.primeCounting (100000000000003 * w) : ℝ) -
      Nat.primeCounting (100000000000002 * w) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.monotone_primeCounting hab))
  linarith only [hcount, mul_le_mul_of_nonneg_left hlog' hdiff, Nat.cast_nonneg (α := ℝ) w]

private lemma finite_indices (k : ℕ) (hk : 1 ≤ k) :
    (bernoulliIntegralDerivativeIndices k).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 interval_lower_bound
  let W := max (max N k) (max 100000000000000 (10000000000000000 ^ 24))
  refine (Set.finite_Iio ((100000000000000 * W) ^ 2 + k)).subset ?_
  intro n hn
  change n < (100000000000000 * W) ^ 2 + k
  by_contra! h
  let m := n - k + 1
  let w := m.sqrt / 100000000000000
  have hkn : k ≤ n := by omega
  have hroot : 100000000000000 * W ≤ m.sqrt := Nat.le_sqrt'.mpr (by unfold m; omega)
  have hW : W ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  obtain ⟨hNk, hC⟩ := max_le_iff.mp hW
  obtain ⟨hNw, hkw⟩ := max_le_iff.mp hNk
  obtain ⟨hw, hpow⟩ := max_le_iff.mp hC
  have hm₁ : (100000000000000 * w) ^ 2 ≤ m := Nat.le_sqrt'.mp (Nat.mul_div_le _ _)
  have hm₂ : m < (100000000000001 * w) ^ 2 := by
    apply (Nat.lt_succ_sqrt' m).trans_le
    apply Nat.pow_le_pow_left
    have hdiv : m.sqrt < (w + 1) * 100000000000000 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self w)
    calc
      m.sqrt + 1 ≤ (w + 1) * 100000000000000 := hdiv
      _ = 100000000000000 * w + 100000000000000 := by ring
      _ ≤ 100000000000000 * w + w := Nat.add_le_add_left hw _
      _ = 100000000000001 * w := by ring
  exact (hN w hNw).not_ge (interval_upper_bound hk hkn hn rfl hkw hpow hm₁ hm₂)

/-- **Finitely many Bernoulli polynomials have an integral $k$-th derivative.** For $k \ge 1$ let
$\overline{\mathcal{S}}_k$ be the set of $n \ge 1$ such that the $k$-th derivative $B_n^{(k)}(x)$
of the Bernoulli polynomial $B_n(x)$ has integer coefficients. For every $k \ge 1$ the set
$\overline{\mathcal{S}}_k$ is finite and
$\overline{\mathcal{S}}_k \subseteq \overline{\mathcal{S}}_{k+1}$.

The paper writes $\subset$ for this inclusion; its proof gives inclusion, not strict inclusion.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Theorem 14
(`jis-2024-24.2.8-thm-14`). -/
public theorem bernoulliIntegralDerivativeIndices_finite_and_mono :
    (∀ k : ℕ, 1 ≤ k → (bernoulliIntegralDerivativeIndices k).Finite) ∧
    ∀ k : ℕ, 1 ≤ k →
      bernoulliIntegralDerivativeIndices k ⊆ bernoulliIntegralDerivativeIndices (k + 1)
    := by
  refine ⟨finite_indices, ?_⟩
  intro k _ n hn
  obtain ⟨hn₁, hcoeff⟩ := mem_bernoulliIntegralDerivativeIndices_iff.mp hn
  refine mem_bernoulliIntegralDerivativeIndices_iff.mpr ⟨hn₁, fun i => ?_⟩
  rw [Function.iterate_succ_apply', coeff_derivative, ← Nat.cast_add_one]
  apply Nat.dvd_one.mp
  refine (Rat.mul_den_dvd _ _).trans ?_
  rw [hcoeff, Rat.den_natCast, one_mul]

end MetaMathlibExt
