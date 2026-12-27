/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.DerivativeDenominator
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DivisorCountBound
import MathlibExt.NumberTheory.FareyNumeratorFormula
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshShortInterval
import MathlibExt.NumberTheory.PrimeCounting.LaishramRamanujanPrimeBound
import MathlibExt.NumberTheory.TotientLogLowerBound

/-!
# Growth of the large-prime part of the Bernoulli difference denominator

For every fixed positive `k`, the product of the primes `p > √n` with base-`p` digit sum at least
`p` eventually exceeds `(n + 1) ⋯ (n + k)`.

## References

* [Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
  Integral Coefficients* (Lemma 18)][kellner2024finiteness]
-/

namespace MetaMathlibExt

open Finset Filter ArithmeticFunction Chebyshev
open scoped Topology

private lemma coprime_prefix_error (q b : ℕ) (hq : 0 < q) :
    |(((Ioc 0 b).filter q.Coprime).card : ℚ) - b * (q.totient : ℚ) / q| ≤ q.divisors.card := by
  have h := MathlibExt.NumberTheory.FareyNumeratorWanted.card_coprime_Ioc_mul_lower
    q b 0 hq (by simp)
  simp only [zero_mul, Nat.cast_zero, sub_zero] at h
  rw [h, sub_sub_cancel_left, abs_neg]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℚ) := by
      gcongr with d hd
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((b % d : ℕ) : ℚ) / d)]
      have hμ : |((moebius d : ℤ) : ℚ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      have hrem : ((b % d : ℕ) : ℚ) / d ≤ 1 := by
        rw [div_le_one (by exact_mod_cast Nat.pos_of_mem_divisors hd)]
        exact_mod_cast (Nat.mod_lt b (Nat.pos_of_mem_divisors hd)).le
      exact (mul_le_mul_of_nonneg_right hμ (by positivity)).trans ((one_mul _).le.trans hrem)
    _ = _ := by simp

private lemma coprime_interval_bound {q A B : ℕ} (hq : 0 < q) (hAB : A ≤ B) :
    (((Ioc A B).filter q.Coprime).card : ℝ) ≤
      ((B : ℝ) - A) * q.totient / q + 2 * q.divisors.card := by
  have hdisj := disjoint_filter_filter (p := q.Coprime) (q := q.Coprime)
    (Ioc_disjoint_Ioc_of_le (a := 0) (d := B) (le_refl A))
  have h := (abs_le.mp (coprime_prefix_error q B hq)).2
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) hAB, filter_union, card_union_of_disjoint hdisj,
    Nat.cast_add] at h
  have hb : (((Ioc A B).filter q.Coprime).card : ℚ) ≤
      ((B : ℚ) - A) * q.totient / q + 2 * q.divisors.card := by
    rw [sub_mul, sub_div]
    linarith [(abs_le.mp (coprime_prefix_error q A hq)).1]
  have hc := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hc
  exact hc

private lemma eventually_divisor_count_small :
    ∀ᶠ q : ℕ in atTop, 10000 * (q.divisors.card : ℝ) ≤ q.totient := by
  have ht : Tendsto (fun q : ℕ => Real.sqrt q) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := ht.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 100000))
  filter_upwards [hlog, ht.eventually_ge_atTop 100000, eventually_ge_atTop 1] with q hl hs hq
  have hq' : (0 : ℝ) ≤ q := by positivity
  have hs' := Real.sq_sqrt hq'
  have hn := Real.natLog_le_logb q 2
  rw [← hs', Real.logb_pow] at hn
  have ha : Real.logb 2 (Real.sqrt q) ≤ Real.sqrt q / 100000 := by
    simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_comm] using
      (le_abs_self _).trans hl
  norm_num at hn
  have hb : (1 + (Nat.log 2 q : ℝ)) * 20000 ≤ Real.sqrt q := by linarith
  have ht' := Nat.totient_mul_one_add_log_ge q hq
  have hqpos : 0 < 1 + (Nat.log 2 q : ℝ) := by positivity
  apply le_of_mul_le_mul_left (a := 1 + (Nat.log 2 q : ℝ)) _ hqpos
  apply le_trans _ ht'
  have hd := card_divisors_le_two_mul_sqrt q
  calc
    _ ≤ (1 + (Nat.log 2 q : ℝ)) * (10000 * (2 * Real.sqrt q)) := by gcongr
    _ = ((1 + (Nat.log 2 q : ℝ)) * 20000) * Real.sqrt q := by ring
    _ ≤ Real.sqrt q * Real.sqrt q := by gcongr
    _ = q := Real.mul_self_sqrt hq'

-- Sieve each residue class over a block of q m³ consecutive integers.
private lemma block_progression_bound {b q a m : ℕ} (hm : 10 ≤ m) (hq : 0 < q)
    (ha : q.Coprime a) :
    (((Ioc b (b + q * m ^ 3)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) *
      q.totient * Real.log m ≤ 2 * (q * m ^ 3 : ℕ) := by
  let u := Real.sqrt ((m : ℝ) ^ 3)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : u ^ 2 = (m : ℝ) ^ 3 := Real.sq_sqrt (by positivity)
  have hu' : 1 < u := by
    have : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hm' 3]
  have h := Nat.brun_titchmarsh_short_interval (X := b + q * m ^ 3) (Y := q * m ^ 3)
    (Nat.le_add_left ..) ha hq hm (u := u) (by simp [u, hq'.ne']) hu'
  rw [Nat.primeCountingMod_diff, Nat.add_sub_cancel_right] at h
  have hL : (0 : ℝ) < (q * m ^ 3 : ℕ) := by positivity
  have hl := Real.log_pos hu'
  have hmpos : (0 : ℝ) < m := by linarith
  have hlog : 0 < Real.log m := Real.log_pos (by linarith)
  rw [hu, show (m : ℝ) ^ 2 / (4 * m ^ 3) = 1 / (4 * m) by field_simp] at h
  have hsmall : 1 / (4 * (m : ℝ)) ≤ 1 / Real.log m :=
    one_div_le_one_div_of_le hlog (by linarith [Real.log_le_sub_one_of_pos hmpos])
  have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hl.le)
  rw [div_mul_eq_mul_div, div_le_iff₀ hL] at h'
  apply le_of_mul_le_mul_left (a := Real.log u) _ hl
  have H := mul_le_mul_of_nonneg_right h' hlog.le
  field_simp at H ⊢
  linarith only [H]

-- Count all fibers of a p + q ⌊n/p⌋ using their residue classes modulo q.
private lemma count_block_fibers {b q a m n A B : ℕ} (hm : 10 ≤ m) (hq : 0 < q)
    (hqb : q ≤ b) (ha : q.Coprime a) (s : Finset ℕ)
    (hs : ∀ p ∈ s, b < p ∧ p ≤ b + q * m ^ 3 ∧ p.Prime)
    (hz : ∀ p ∈ s, a * p + q * (n / p) ∈ Ioc A B) :
    (s.card : ℝ) * q.totient * Real.log m ≤
      ((Ioc A B).filter q.Coprime).card * (2 * (q * m ^ 3 : ℕ) : ℝ) := by
  classical
  let f := fun p : ℕ => a * p + q * (n / p)
  let S := (Ioc A B).filter q.Coprime
  have hc {p} (hp : p ∈ s) : q.Coprime p :=
    ((hs p hp).2.2.coprime_iff_not_dvd.mpr fun h => (hqb.trans_lt (hs p hp).1).not_ge
      (Nat.le_of_dvd hq h)).symm
  have hf : ∀ p ∈ s, f p ∈ S := fun p hp => mem_filter.mpr ⟨hz p hp, by
    simpa [f, Nat.coprime_add_mul_right_right] using ha.mul_right (hc hp)⟩
  have hpos : 0 ≤ Real.log m := Real.log_natCast_nonneg _
  have bound (z : ℕ) : ((s.filter (fun p => f p = z)).card : ℝ) * q.totient *
      Real.log m ≤ 2 * (q * m ^ 3 : ℕ) := by
    by_cases he : (s.filter (fun p => f p = z)).Nonempty
    · obtain ⟨r, hr⟩ := he
      obtain ⟨hr, hfr⟩ := mem_filter.mp hr
      apply le_trans _ (block_progression_bound hm hq (hc hr) (b := b))
      gcongr
      intro p hp
      obtain ⟨hp, hfp⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs p hp).1, (hs p hp).2.1⟩, (hs p hp).2.2, ?_⟩
      apply Nat.ModEq.cancel_left_of_coprime ha
      have h : f p ≡ f r [MOD q] := (hfp.trans hfr.symm) ▸ Nat.ModEq.refl _
      simpa [f, Nat.ModEq, Nat.add_mod] using h
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul, zero_mul]
      positivity
  change _ ≤ (S.card : ℝ) * _
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, sum_mul, sum_mul]
  exact (sum_le_sum fun z _ => bound z).trans_eq (by simp)

-- The slope is close to one but separated from one, so its approximant has large denominator.
private lemma block_slope {m K : ℕ} {β ε : ℝ} (hm : 10000 ≤ m) (hε : 0 < ε)
    (hεK : 10 * ε * (K + 1 : ℕ) ≤ 1) (hε' : ε ≤ 1 / 10000)
    (hmε : 1 / (m : ℝ) ^ 4 < ε) (hβ₀ : 1 - 6 * ε ≤ β) (hβ₁ : β ≤ 1 - ε) :
    ∃ a q : ℕ, 0 < q ∧ K ≤ q ∧ q ≤ m ^ 4 ∧ q.Coprime a ∧ 0 < a ∧
      |(a : ℝ) / q - β| ≤ 1 / ((m : ℝ) ^ 4 * q) := by
  obtain ⟨r, h, hr⟩ := Real.exists_rat_abs_sub_le_and_den_le β
    (n := m ^ 4) (by positivity)
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hq₁ : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h' : |β - r| ≤ 1 / ((m : ℝ) ^ 4 * r.den) := by
    apply h.trans
    push_cast
    gcongr; linarith
  have h'' := h'.trans (show 1 / ((m : ℝ) ^ 4 * r.den) ≤ 1 / (m : ℝ) ^ 4 by
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) hq₁)
  have ⟨hl, hu⟩ := abs_le.mp h''
  have hr₁ : (r : ℝ) < 1 := by linarith
  have hr₀ : 0 < (r : ℝ) := by linarith
  rw [Rat.cast_def] at hr₀ hr₁
  have hn : (0 : ℤ) < r.num := by exact_mod_cast (div_pos_iff_of_pos_right hq).mp hr₀
  have hd : r.num < (r.den : ℤ) := by exact_mod_cast (div_lt_one hq).mp hr₁
  have hgap : (1 : ℝ) ≤ (r.den : ℝ) - r.num := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ ↑r.den - r.num)
  have hδ : (1 - (r : ℝ)) * r.den ≤ 7 * ε * r.den := by gcongr; linarith
  rw [Rat.cast_def] at hδ
  field_simp at hδ
  have hK : K ≤ r.den := by
    by_contra! hh
    have hK' : (r.den : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (by omega : r.den ≤ K + 1)
    nlinarith [mul_le_mul_of_nonneg_left hK' hε.le]
  refine ⟨r.num.natAbs, r.den, r.pos, hK, hr, r.reduced.symm, by omega, ?_⟩
  rw [Rat.cast_def] at h'
  rw [abs_sub_comm]
  simpa only [Nat.cast_natAbs, abs_of_pos hn] using h'

-- Above the square root there are at most two digits.
private lemma two_digit_sum {n p : ℕ} (hp : 1 < p) (hnp : n < p ^ 2) (hpn : p ≤ n) :
    (p.digits n).sum = n % p + n / p := by
  have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by simpa [pow_two] using hnp)
  rw [Nat.digits_def' hp (by omega), Nat.digits_of_lt p _ (Nat.div_pos hpn (by omega)).ne' hdiv]
  simp

-- A prime just above the square root which fails the digit test has a small remainder.
private lemma small_remainder {n p : ℕ} (hp : 1 < p) (hnp : n < p ^ 2) (hpn : p ≤ n)
    (hbad : (p.digits n).sum < p) {ε : ℝ} (hs : (1 - ε) * (p : ℝ) ^ 2 ≤ n) :
    ((n % p : ℕ) : ℝ) / p ≤ ε := by
  rw [two_digit_sum hp hnp hpn] at hbad
  have h : n % p + n / p + 1 ≤ p := hbad
  have hd := Nat.div_add_mod n p
  have hr := Nat.mod_lt n (by omega : 0 < p)
  have hmul := Nat.mul_le_mul_left p h
  have hb : p * (n % p) + n ≤ p ^ 2 := by nlinarith
  have hb' : (p : ℝ) * (n % p : ℕ) + n ≤ (p : ℝ) ^ 2 := by exact_mod_cast hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  apply (div_le_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left (a := (p : ℝ)) _ hpos
  linarith only [hb', hs]

-- On a short block the reciprocal differs quadratically from its tangent.
private lemma reciprocal_tangent {x y n α : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hn : 0 ≤ n) (hnx : n ≤ x ^ 2) :
    |n / y + α * y - (n / x + α * x)| ≤
      |α - n / x ^ 2| * (y - x) + (y - x) ^ 2 / x := by
  have hy : 0 < y := hx.trans_le hxy
  have h : n / y + α * y - (n / x + α * x) =
      (α - n / x ^ 2) * (y - x) + (n / x ^ 2) * ((y - x) ^ 2 / y) := by
    field_simp; ring
  rw [h]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (by positivity :
    0 ≤ n / x ^ 2 * ((y - x) ^ 2 / y))]
  gcongr
  calc
    _ ≤ 1 * ((y - x) ^ 2 / y) := by gcongr; exact (div_le_one (by positivity)).mpr hnx
    _ ≤ _ := by rw [one_mul]; gcongr

-- With q ≤ m⁴ the block length q m³ is at most m⁷, making its squared length small
-- compared with b ≥ m¹⁶. The slope approximation controls the linear term.
private lemma tangent_on_block {n b p a q m : ℕ} (hm : 10000 ≤ m) (hq : 0 < q)
    (hb : m ^ 16 ≤ b) (hn : n ≤ b ^ 2) (hQ : q ≤ m ^ 4)
    (hp : b ≤ p) (hL : p ≤ b + q * m ^ 3)
    (ha : |(a : ℝ) / q - n / (b : ℝ) ^ 2| ≤ 1 / ((m : ℝ) ^ 4 * q)) :
    |(n : ℝ) / p + (a : ℝ) / q * p - (n / (b : ℝ) + (a : ℝ) / q * b)| ≤ 2 / m := by
  have hm' : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb' : (m : ℝ) ^ 16 ≤ b := by exact_mod_cast hb
  have hm0 : (0 : ℝ) < m := by linarith
  have hb0 : (0 : ℝ) < b := (by positivity : 0 < (m : ℝ) ^ 16).trans_le hb'
  have hp' : (b : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - b ≤ q * (m : ℝ) ^ 3 := by
    have : (p : ℝ) ≤ b + q * (m : ℝ) ^ 3 := by exact_mod_cast hL
    linarith
  have hq₁ : (q : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hQ
  refine (reciprocal_tangent hb0 hp' (Nat.cast_nonneg n) (by exact_mod_cast hn)).trans ?_
  calc
    _ ≤ 1 / ((m : ℝ) ^ 4 * q) * (q * (m : ℝ) ^ 3) + (((m : ℝ) ^ 4) * m ^ 3) ^ 2 / m ^ 16 := by
      gcongr
      apply hd.trans
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m) (show 15 ≤ (16 : ℕ) by decide),
        mul_nonneg hq'.le (sub_nonneg.mpr (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m)
          (show 15 ≤ (16 : ℕ) by decide)))]

private def largePrimes (n : ℕ) := (Finset.range (n + 1)).filter
  (fun p => p.Prime ∧ n < p ^ 2 ∧ p ≤ (p.digits n).sum)

-- A lower bound on the number of qualifying primes suffices; no asymptotic is needed.
private theorem descFactorial_lt_of_card {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcard : 3 * k ≤ (largePrimes n).card) :
    (n + k).descFactorial k < bernoulliDiffDenominatorLargePart n := by
  let b := n.sqrt + 1
  have hb : n < b ^ 2 := by simpa [b, pow_two] using Nat.lt_succ_sqrt n
  have hb₂ : 2 ≤ b := by
    by_contra! h
    have : b = 1 := by dsimp [b] at *; omega
    simp [this] at hb
    omega
  have hcube : n + k < b ^ 3 := by nlinarith [Nat.mul_le_mul_right (b ^ 2) hb₂]
  calc
    (n + k).descFactorial k ≤ (n + k) ^ k := Nat.descFactorial_le_pow _ _
    _ < (b ^ 3) ^ k := Nat.pow_lt_pow_left hcube (by omega)
    _ = b ^ (3 * k) := (pow_mul ..).symm
    _ ≤ b ^ (largePrimes n).card := Nat.pow_le_pow_right (by omega) hcard
    _ = ∏ _p ∈ largePrimes n, b := (Finset.prod_const b).symm
    _ ≤ ∏ p ∈ largePrimes n, p := Finset.prod_le_prod fun p hp =>
      Nat.succ_le_of_lt (Nat.sqrt_lt.mpr (by simpa [pow_two] using (Finset.mem_filter.mp hp).2.2.1))
    _ = bernoulliDiffDenominatorLargePart n := rfl

-- For an excluded prime, replacing n/p by its floor changes the linearized expression
-- by little: its fractional part is the small remainder divided by p.
private lemma fiber_window {n b p a q m : ℕ} (hm : 10000 ≤ m) (hq : 0 < q)
    (hb : m ^ 16 ≤ b) (hn : n ≤ b ^ 2) (hQ : q ≤ m ^ 4)
    (hp : b ≤ p) (hL : p ≤ b + q * m ^ 3)
    (ha : |(a : ℝ) / q - n / (b : ℝ) ^ 2| ≤ 1 / ((m : ℝ) ^ 4 * q))
    (hr : ((n % p : ℕ) : ℝ) / p ≤ 1 / 2000) :
    let T := (q : ℝ) * ((n : ℝ) / b + (a : ℝ) / q * b)
    |((a * p + q * (n / p) : ℕ) : ℝ) - T| < q / 1000 := by
  dsimp only
  have h := tangent_on_block hm hq hb hn hQ hp hL ha
  have hm' : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (0 : ℝ) < p := by
    exact_mod_cast ((pow_pos (by omega : 0 < m) 16).trans_le (hb.trans hp))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiv : ((n / p : ℕ) : ℝ) = (n : ℝ) / p - ((n % p : ℕ) : ℝ) / p := by
    have hd : (p : ℝ) * (n / p : ℕ) + (n % p : ℕ) = n := by exact_mod_cast Nat.div_add_mod n p
    field_simp
    linarith
  have hmle : 2 / (m : ℝ) ≤ 1 / 5000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  push_cast
  rw [hdiv, show (a : ℝ) * p + q * ((n : ℝ) / p - ((n % p : ℕ) : ℝ) / p) -
      q * ((n : ℝ) / b + (a : ℝ) / q * b) =
      q * ((n / p + (a : ℝ) / q * p - (n / b + (a : ℝ) / q * b)) - ((n % p : ℕ) : ℝ) / p) by
        field_simp
        ring,
    abs_mul, abs_of_pos hq']
  have habs := abs_sub (n / (p : ℝ) + (a : ℝ) / q * p - (n / (b : ℝ) + (a : ℝ) / q * b))
    (((n % p : ℕ) : ℝ) / p)
  rw [abs_of_nonneg (by positivity : 0 ≤ ((n % p : ℕ) : ℝ) / p)] at habs
  calc
    _ < (q : ℝ) * (1 / 1000) := by gcongr; linarith only [habs, h, hmle, hr]
    _ = _ := by ring

-- The short interval of possible fiber labels contains few reduced residues.
private lemma count_bad_block {n b q a m : ℕ} (hm : 10000 ≤ m) (hq : 10000 ≤ q)
    (hb : m ^ 16 ≤ b) (hn : n ≤ b ^ 2) (hQ : q ≤ m ^ 4) (hpos : 0 < a) (hcop : q.Coprime a)
    (hτ : 10000 * (q.divisors.card : ℝ) ≤ q.totient)
    (ha : |(a : ℝ) / q - n / (b : ℝ) ^ 2| ≤ 1 / ((m : ℝ) ^ 4 * q))
    (s : Finset ℕ) (hs : ∀ p ∈ s, b < p ∧ p ≤ b + q * m ^ 3 ∧ p.Prime)
    (hr : ∀ p ∈ s, ((n % p : ℕ) : ℝ) / p ≤ 1 / 2000) :
    (s.card : ℝ) * Real.log m ≤ (q * m ^ 3 : ℕ) / 100 := by
  let T := (q : ℝ) * ((n : ℝ) / b + (a : ℝ) / q * b)
  let A := ⌊T - q / 1000⌋₊
  let B := ⌊T + q / 1000⌋₊
  have hqb := hQ.trans ((Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 4 ≤ 16)).trans hb)
  have hq' : (10000 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hT : (q : ℝ) ≤ T := by
    have h₁ : (q : ℝ) ≤ b := by exact_mod_cast hqb
    have h₂ : (1 : ℝ) ≤ a := by exact_mod_cast hpos
    have he : T = q * ((n : ℝ) / b) + a * b := by dsimp [T]; field_simp
    rw [he]; nlinarith [mul_nonneg (Nat.cast_nonneg q) (show 0 ≤ (n : ℝ) / b by positivity),
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) b)]
  have hAB : A ≤ B := Nat.floor_mono (by linarith : T - q / 1000 ≤ T + q / 1000)
  have hw : (B : ℝ) - A ≤ (q : ℝ) / 400 := by
    have h₁ := Nat.lt_floor_add_one (T - q / 1000)
    have h₂ := Nat.floor_le (by linarith : 0 ≤ T + q / 1000)
    dsimp [A, B]; linarith
  have hcard := coprime_interval_bound (q := q) (by omega) hAB
  have hsmall : (((Ioc A B).filter q.Coprime).card : ℝ) ≤ q.totient / 200 := by
    have h₁ : ((B : ℝ) - A) * q.totient / q ≤ (q / 400 : ℝ) * q.totient / q := by gcongr
    rw [show (q / 400 : ℝ) * q.totient / q = q.totient / 400 by field_simp] at h₁
    linarith only [hcard, hτ, h₁]
  have h := count_block_fibers (n := n) (by omega : 10 ≤ m) (by omega : 0 < q) hqb hcop s hs
    (A := A) (B := B) (fun p hp => by
      have ht := abs_lt.mp (fiber_window hm (by omega) hb hn hQ (hs p hp).1.le
        (hs p hp).2.1 ha (hr p hp))
      change -(q / 1000 : ℝ) < _ - T ∧ _ - T < _ at ht
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (by linarith),
        Nat.le_floor (by linarith)⟩)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  apply le_of_mul_le_mul_left (a := (q.totient : ℝ)) _ hφ
  have hh := h.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
  linarith only [hh]

private lemma band_slope {x b ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (he : ε ≤ 1 / 10000)
    (hb : (1 + ε) * x ≤ b) (hb' : b ≤ (1 + 3 * ε) * x) :
    1 - 6 * ε ≤ x ^ 2 / b ^ 2 ∧ x ^ 2 / b ^ 2 ≤ 1 - ε := by
  have hpos : 0 < b := by nlinarith
  have h₀ : (1 - 6 * ε) * (1 + 3 * ε) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε, pow_pos hε 3]
  have hε₂ : 0 ≤ 1 - ε - ε ^ 2 := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  have h₁ : 1 ≤ (1 - ε) * (1 + ε) ^ 2 := by nlinarith [mul_nonneg hε.le hε₂]
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ (1 - 6 * ε) * (((1 + 3 * ε) * x) ^ 2) := by gcongr; linarith
      _ ≤ x ^ 2 := by rw [mul_pow, ← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) h₀
  · calc
      _ ≤ (1 - ε) * (((1 + ε) * x) ^ 2) := by
        rw [mul_pow, ← mul_assoc]; exact le_mul_of_one_le_left (sq_nonneg _) h₁
      _ ≤ _ := by gcongr; linarith

-- In a fixed relative interval the sum of the prime weights is asymptotic to its length.
private lemma eventually_theta_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, (b - a) * x / 2 ≤ theta (b * x) - theta (a * x) := by
  have ht (c : ℝ) (hc : 0 < c) : Tendsto (fun x : ℝ => theta (c * x) / x) atTop (𝓝 c) := by
    have h := (tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop hc)).mul_const c
    rw [one_mul] at h
    exact h.congr (fun x => by dsimp; field_simp)
  have h := (ht b (ha.trans hab)).sub (ht a ha)
  filter_upwards [h.eventually_const_lt (show (b - a) / 2 < b - a by linarith),
    eventually_gt_atTop (0 : ℝ)] with x hx hx₀
  change (b - a) / 2 < theta (b * x) / x - theta (a * x) / x at hx
  rw [← sub_div, lt_div_iff₀ hx₀] at hx
  linarith

private lemma theta_gap_le_card {u v : ℝ} (huv : u ≤ v) :
    theta v - theta u ≤ (((Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) * Real.log v := by
  let a := ⌊u⌋₊
  let b := ⌊v⌋₊
  have hab : a ≤ b := Nat.floor_mono huv
  rw [theta_eq_theta_coe_floor v, theta_eq_theta_coe_floor u]
  change theta b - theta a ≤ (((Ioc a b).filter Nat.Prime).card : ℝ) * Real.log v
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have ha : a = 0 := Nat.eq_zero_of_le_zero (hab.trans_eq hb)
    simp [hb, ha]
  · have hcard := Nat.primeCountingMod_diff b (b - a) 1 0
    simp only [Nat.primeCountingMod_one, Nat.sub_sub_self hab, Nat.mod_one, and_true] at hcard
    have h := Chebyshev.theta_difference a b hab
    rw [← Nat.cast_sub (Nat.monotone_primeCounting hab), hcard] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Real.log_le_log (by exact_mod_cast hb) ((Nat.le_floor_iff' hb.ne').mp le_rfl)

-- Sum the local estimates from left to right; only the last block can overshoot B.
private lemma sum_blocks {A B M : ℕ} {w : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (hAB : A ≤ B) (h : ∀ b, A ≤ b → b < B → ∃ L, 0 < L ∧ L ≤ M ∧
      (((Ioc b (min (b + L) B)).filter P).card : ℝ) * w ≤ (L : ℝ) / 100) :
    (((Ioc A B).filter P).card : ℝ) * w ≤ ((B : ℝ) - A + M) / 100 := by
  suffices aux : ∀ d b : ℕ, B - b = d → A ≤ b → b ≤ B →
      (((Ioc b B).filter P).card : ℝ) * w ≤ ((B : ℝ) - b + M) / 100 from
    aux _ A rfl le_rfl hAB
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b hd hb hbB
    rcases hbB.lt_or_eq with hlt | rfl
    · obtain ⟨L, hL, hM, hlocal⟩ := h b hb hlt
      rcases le_total B (b + L) with hend | hmid
      · rw [min_eq_right hend] at hlocal
        have hB' : (b : ℝ) ≤ B := by exact_mod_cast hlt.le
        have hM' : (L : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      · rw [min_eq_left hmid] at hlocal
        have ht := ih (B - (b + L)) (by omega) (b + L) rfl (by omega) hmid
        have hdisj := disjoint_filter_filter (p := P) (q := P)
          (Ioc_disjoint_Ioc_of_le (a := b) (d := B) (le_refl (b + L)))
        rw [← Ioc_union_Ioc_eq_Ioc (Nat.le_add_right b L) hmid, filter_union,
          card_union_of_disjoint hdisj, Nat.cast_add, add_mul]
        push_cast at ht
        linarith only [ht, hlocal]
    · simp only [Ioc_self, filter_empty, card_empty, Nat.cast_zero, zero_mul, sub_self, zero_add]
      positivity

private abbrev badPrime (n p : ℕ) : Prop := p.Prime ∧ (p.digits n).sum < p

private lemma count_bad_band {n A B m K : ℕ} {ε x : ℝ} (hx : 2 ≤ x) (hx₂ : x ^ 2 = n)
    (hε : 0 < ε) (he : ε ≤ 1 / 100000) (hK : 10000 ≤ K)
    (heK : 10 * ε * (K + 1 : ℕ) ≤ 1) (hm : 10000 ≤ m) (hmε : 1 / (m : ℝ) ^ 4 < ε)
    (hmx : (m : ℝ) ^ 16 ≤ x) (hA : (1 + ε) * x ≤ A) (hB : (B : ℝ) ≤ (1 + 3 * ε) * x)
    (hAB : A ≤ B) (hτ : ∀ q ≥ K, 10000 * (q.divisors.card : ℝ) ≤ q.totient) :
    (((Ioc A B).filter (badPrime n)).card : ℝ) * Real.log m ≤ ((B : ℝ) - A + m ^ 7) / 100 := by
  classical
  rw [← Nat.cast_pow]
  apply sum_blocks (M := m ^ 7) (w := Real.log m) (badPrime n) hAB
  intro b hb hb'
  have hb₁ : (1 + ε) * x ≤ b := hA.trans (by exact_mod_cast hb)
  have hb₂ : (b : ℝ) ≤ (1 + 3 * ε) * x := (show (b : ℝ) ≤ B by exact_mod_cast hb'.le).trans hB
  have hxb : x < b := lt_of_lt_of_le (by nlinarith) hb₁
  have hb₀ : 0 < (b : ℝ) := by linarith
  have hbs := band_slope (by linarith : 0 < x) hε (by linarith) hb₁ hb₂
  rw [hx₂] at hbs
  obtain ⟨a, q, hq, hKq, hQ, hcop, ha, happ⟩ := block_slope hm hε heK (by linarith) hmε hbs.1 hbs.2
  let L := q * m ^ 3
  refine ⟨L, by dsimp [L]; positivity, ?_, ?_⟩
  · calc L ≤ m ^ 4 * m ^ 3 := by dsimp [L]; gcongr
         _ = _ := by ring
  · apply count_bad_block hm (hK.trans hKq) (by exact_mod_cast hmx.trans hxb.le)
      (by exact_mod_cast (show (n : ℝ) ≤ (b : ℝ) ^ 2 by rw [← hx₂]; gcongr))
      hQ ha hcop (hτ _ hKq) happ
    · intro p hp
      obtain ⟨hpI, hpr, -⟩ := mem_filter.mp hp
      exact ⟨(mem_Ioc.mp hpI).1, (mem_Ioc.mp hpI).2.trans (min_le_left ..), hpr⟩
    · intro p hp
      obtain ⟨hpI, hpr, hbad⟩ := mem_filter.mp hp
      obtain ⟨hp₁, hp₂⟩ := mem_Ioc.mp hpI
      have hbp : (b : ℝ) ≤ p := by exact_mod_cast hp₁.le
      have hpB : (p : ℝ) ≤ B := by exact_mod_cast hp₂.trans (min_le_right ..)
      have hp₃ := band_slope (by linarith : 0 < x) hε (by linarith) (hb₁.trans hbp) (hpB.trans hB)
      have hp' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hnp : n < p ^ 2 := by
        exact_mod_cast (show (n : ℝ) < (p : ℝ) ^ 2 by rw [← hx₂]; gcongr; linarith)
      have hpn : p ≤ n := by
        have h' : (1 + 3 * ε) * x ≤ 2 * x := by gcongr; linarith
        exact_mod_cast ((hpB.trans hB).trans (h'.trans (by nlinarith : 2 * x ≤ (n : ℝ))))
      rw [hx₂, le_div_iff₀ (by positivity)] at hp₃
      exact (small_remainder hpr.one_lt hnp hpn hbad hp₃.1).trans (by linarith)

-- The power scale controls the length of each block and its logarithmic sieve loss.
private lemma exists_block_scale {ε : ℝ} (hε : 0 < ε) (r : ℕ) : ∀ᶠ x : ℝ in atTop,
    ∃ m : ℕ, 10000 ≤ m ∧ 1 / (m : ℝ) ^ 4 < ε ∧ (m : ℝ) ^ 16 ≤ x ∧
      1 + (m : ℝ) ^ 7 ≤ ε * x / 10 ∧ (r : ℝ) * Real.log m ≤ ε * x / 1000 ∧
      Real.log (2 * x) ≤ 33 * Real.log m := by
  let M := fun x : ℝ => ⌊x ^ (1 / 16 : ℝ)⌋₊
  have ht : Tendsto M atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))
  have ht' : Tendsto (fun x => (M x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_ge_atTop 10000,
    ht'.eventually_gt_atTop (10000 * ((r : ℝ) + 1) / ε)] with x hx hm H
  let m := M x
  change 10000 * ((r : ℝ) + 1) / ε < (m : ℝ) at H
  change 10000 ≤ m at hm
  have hm' : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by linarith
  rw [div_lt_iff₀ hε] at H
  have hr : (x ^ (1 / 16 : ℝ)) ^ (16 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hl : (m : ℝ) ^ 16 ≤ x := hr ▸ pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (show 0 ≤ x ^ (1 / 16 : ℝ) by positivity)) 16
  have hu : x ≤ ((m : ℝ) + 1) ^ 16 := by
    rw [← hr]; gcongr; exact (Nat.lt_floor_add_one _).le
  have hm₇ : (m : ℝ) ≤ (m : ℝ) ^ 7 := by simpa using pow_le_pow_right₀ hm₁ (by decide : 1 ≤ 7)
  have hmain : 10000 * ((r : ℝ) + 1) * m ^ 7 ≤ ε * x := calc
    _ ≤ ((m : ℝ) * ε) * m ^ 7 := by gcongr
    _ = ε * (m : ℝ) ^ 8 := by ring
    _ ≤ ε * x := by gcongr; exact (pow_le_pow_right₀ hm₁ (by decide : 8 ≤ 16)).trans hl
  refine ⟨m, hm, ?_, hl, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have h4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by simpa using pow_le_pow_right₀ hm₁ (by decide : 1 ≤ 4)
    nlinarith [mul_le_mul_of_nonneg_right h4 hε.le, Nat.cast_nonneg (α := ℝ) r]
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (by positivity : 0 ≤ (m : ℝ) ^ 7)]
  · have hlog := (Real.log_le_sub_one_of_pos (by linarith : 0 < (m : ℝ))).trans
      (show (m : ℝ) - 1 ≤ (m : ℝ) ^ 7 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) r)]
  · have hmx : 2 * x ≤ (m : ℝ) ^ 33 := calc
      _ ≤ (m : ℝ) * ((m : ℝ) ^ 2) ^ 16 := by
        apply mul_le_mul (by linarith) (hu.trans ?_) hx.le (by positivity)
        gcongr
        nlinarith
      _ = _ := by ring
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hmx

-- Compare the number of all primes in a fixed band above √n with the sieve upper bound
-- for the primes that fail the digit test. The band width ε is fixed before n varies.
private lemma eventually_many_large_primes (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, r ≤ (largePrimes n).card := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_divisor_count_small
  let K := max 10000 N
  let ε : ℝ := 1 / (1000000 * ((K : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : ε ≤ 1 / 100000 := by dsimp [ε]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) K]
  have heK : 10 * ε * (K + 1 : ℕ) ≤ 1 := by dsimp [ε]; push_cast; field_simp; linarith
  let u : ℝ := 1 + 2 * ε
  let v : ℝ := 1 + 3 * ε
  have hu : 0 < u := by dsimp [u]; positivity
  have huv : u < v := by dsimp [u, v]; linarith
  have hv : v ≤ 2 := by dsimp [v]; linarith
  have hxlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hxlim.eventually_ge_atTop 2, hxlim.eventually (exists_block_scale hε r),
    hxlim.eventually (eventually_theta_gap hu huv)] with n hx hs hg
  let x := Real.sqrt n
  change 2 ≤ x at hx
  have hx₂ : x ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨m, hm, hmε, hmx, hlen, hr, hlog⟩ := hs
  change 1 + (m : ℝ) ^ 7 ≤ ε * x / 10 at hlen
  change (r : ℝ) * Real.log m ≤ ε * x / 1000 at hr
  change Real.log (2 * x) ≤ 33 * Real.log m at hlog
  let A := ⌊u * x⌋₊
  let B := ⌊v * x⌋₊
  have huv' : u * x ≤ v * x := by gcongr
  have hAB : A ≤ B := Nat.floor_mono huv'
  have hB : (B : ℝ) ≤ v * x := Nat.floor_le (by have := hu.trans huv; positivity)
  have hAl : u * x < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA : (1 + ε) * x ≤ A := by dsimp [u] at hAl; nlinarith [show 0 ≤ (m : ℝ) ^ 7 by positivity]
  have hbad := count_bad_band hx hx₂ hε he (le_max_left ..) heK hm hmε hmx hA hB hAB
    (fun q hq => hN q ((le_max_right ..).trans hq))
  have hwidth : (B : ℝ) - A ≤ ε * x + 1 := by dsimp [v] at hB; dsimp [u] at hAl; linarith
  let S := (Ioc A B).filter Nat.Prime
  let F := (Ioc A B).filter (badPrime n)
  have hsub : S ⊆ F ∪ largePrimes n := by
    intro p hp
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    by_cases h : (p.digits n).sum < p
    · exact mem_union_left _ (mem_filter.mpr ⟨hI, hprime, h⟩)
    · have hpx : x < p := lt_of_le_of_lt (by nlinarith : x ≤ (A : ℝ))
          (by exact_mod_cast (mem_Ioc.mp hI).1)
      have hsq : n < p ^ 2 := by exact_mod_cast (show (n : ℝ) < (p : ℝ) ^ 2 by rw [← hx₂]; gcongr)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range_succ_iff.mpr
        ((le_of_not_gt h).trans (Nat.digit_sum_le p n)), hprime, hsq, le_of_not_gt h⟩)
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  have hcount : (S.card : ℝ) ≤ F.card + ((largePrimes n).card : ℝ) := by exact_mod_cast hcard
  have hweight := theta_gap_le_card huv'
  change _ ≤ (S.card : ℝ) * Real.log (v * x) at hweight
  have hlog' : Real.log (v * x) ≤ 33 * Real.log m :=
    (Real.log_le_log (by have := hu.trans huv; positivity) (by gcongr)).trans hlog
  have hgap : ε * x / 2 ≤ (S.card : ℝ) * (33 * Real.log m) := by
    change (v - u) * x / 2 ≤ _ at hg
    rw [show v - u = ε by dsimp [u, v]; ring] at hg
    exact (hg.trans hweight).trans (mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg _))
  by_contra! hlt
  have hlt' : ((largePrimes n).card : ℝ) ≤ r := by exact_mod_cast hlt.le
  have htotal := mul_le_mul_of_nonneg_right (hcount.trans (add_le_add le_rfl hlt'))
    (Real.log_natCast_nonneg m)
  change (F.card : ℝ) * Real.log m ≤ _ at hbad
  nlinarith only [hgap, htotal, hbad, hwidth, hlen, hr, mul_pos hε (show 0 < x by linarith)]

/-- **$\mathbb{D}^+_n$ eventually exceeds every fixed rising product.** Write $s_p(n)$ for the sum
of the base-$p$ digits of $n$ and let $\mathbb{D}^+_n$ be the product of the primes $p$ with
$p^2 > n$ and $s_p(n) \ge p$. For every $k \ge 1$ there is $N$ such that
$\mathbb{D}^+_n > (n + 1)(n + 2) \cdots (n + k)$ for all $n > N$.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Lemma 18
(`jis-2024-24.2.8-lem-18`). -/
public theorem bernoulliDiffDenominatorLargePart_eventually_gt_descFactorial (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ n, N < n → (n + k).descFactorial k < bernoulliDiffDenominatorLargePart n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_many_large_primes (3 * k))
  refine ⟨max N k, fun n hn => ?_⟩
  exact descFactorial_lt_of_card hk ((le_max_right N k).trans hn.le)
    (hN n ((le_max_left N k).trans hn.le))

end MetaMathlibExt
