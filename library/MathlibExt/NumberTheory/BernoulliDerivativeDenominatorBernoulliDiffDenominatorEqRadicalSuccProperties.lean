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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshShortInterval
import MathlibExt.NumberTheory.PrimeNumberTheorem
import MathlibExt.NumberTheory.PrimeCounting.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Choose
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Bernoulli difference denominators equal to the radical of the successor

`MetaMathlibExt.bernoulliDiffDenominator_eq_radical_succ_properties` proves that the positive
indices with this equality form a finite set. Their successors are composite. For odd indices
the coprime part at the successor is one, and every even index is a positive power of two.

For finiteness, suppose the denominator divides the successor. For primes just above √n,
the two base-p digits of n then force n / p to be close to an integer. On short intervals,
a rational approximation to the slope of n / x gives a restriction on the residue classes
of these primes. The Brun–Titchmarsh bound on these classes contradicts the prime number
theorem for sufficiently large n.
-/

open Filter Finset Real UniqueFactorizationMonoid

namespace MetaMathlibExt

-- The two digit criterion leaves only a small error when replacing n / p by an integer.
private theorem small_error {n p : ℕ} (hd : bernoulliDiffDenominator n ∣ n + 1)
    (hp : p.Prime) (hlarge : 100000000 ≤ p) (hpn : p ≤ n) (hnp : n < p * p)
    (hnear : (999999999 : ℝ) * p ^ 2 ≤ 1000000000 * n) :
    ∃ k : ℕ, |(n : ℝ) / p - k| ≤ 1 / 100000000 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq := Nat.div_pos hpn hp.pos
  have hr := Nat.mod_lt n hp.pos
  have hdecomp : (n : ℝ) = ↑(n % p) + (p : ℝ) * ↑(n / p) := by
    exact_mod_cast (Nat.mod_add_div n p).symm
  by_cases h : p ≤ n % p + n / p
  · have hdiv : p ∣ n + 1 := by
      apply dvd_trans _ hd
      apply Finset.dvd_prod_of_mem
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ?_⟩
      rw [Nat.digits_def' hp.one_lt (by omega : 0 < n),
        Nat.digits_of_lt p _ hq.ne' ((Nat.div_lt_iff_lt_mul hp.pos).mpr hnp)]
      simpa using h
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    have hke : (n : ℝ) + 1 = p * (k : ℝ) := by exact_mod_cast hk
    rw [abs_le, sub_le_iff_le_add, div_le_iff₀ hp0, le_sub_iff_add_le, le_div_iff₀ hp0]
    have hp1 : (100000000 : ℝ) ≤ p := by exact_mod_cast hlarge
    constructor <;> linarith
  · refine ⟨n / p, ?_⟩
    have hb : (↑(n % p) : ℝ) + ↑(n / p) + 1 ≤ p := by
      exact_mod_cast (show n % p + n / p + 1 ≤ p by omega)
    have hm : (↑(n % p) : ℝ) < p := by exact_mod_cast hr
    rw [abs_le, sub_le_iff_le_add, div_le_iff₀ hp0, le_sub_iff_add_le, le_div_iff₀ hp0]
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) (n % p)]
    · apply le_of_mul_le_mul_left _ hp0
      nlinarith [mul_le_mul_of_nonneg_right hb hp0.le,
        mul_le_mul_of_nonneg_right (sub_nonneg.mpr hm.le) hp0.le]

-- If every prime factor is at most M, the Euler product for q / φ(q) is at most M.
private theorem product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p)
    (M : ℕ) (hM : 1 ≤ M) (hb : ∀ p ∈ s, p ≤ M) :
    ∏ p ∈ s, p ≤ M * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max generalizing M with
  | empty => simpa using hM
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha2 := hs a (mem_insert_self ..)
    have haM := hb a (mem_insert_self ..)
    rw [prod_insert ha, prod_insert ha]
    have h := ih (fun p hp => hs p (mem_insert_of_mem hp)) (a - 1) (by omega)
      (fun p hp => Nat.le_sub_one_of_lt (hlt p hp))
    exact Nat.mul_le_mul haM h

-- Choose a divisor m so a short interval meets few lifts of each unit modulo m.
private theorem choose_modulus {q : ℕ} (hq : 10000000 ≤ q) :
    ∃ d m : ℕ, q = d * m ∧
      512 * (d / 10000000 + 2) * m.totient ≤ q.totient := by
  by_cases h : ∃ p ∈ q.primeFactors, 4096 ≤ p
  · obtain ⟨p, hp, hp4⟩ := h
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hp
    refine ⟨p, m, hm, ?_⟩
    rw [hm]
    by_cases hd : p ∣ m
    · rw [Nat.totient_mul_of_dvd hd]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hpr hd]
      exact Nat.mul_le_mul_right _ (by omega)
  · have hs (p) (hp : p ∈ q.primeFactors) := (Nat.prime_of_mem_primeFactors hp).two_le
    have ht := product_bound q.primeFactors hs 4096 (by decide)
      (fun p hp => le_of_not_ge fun hle => h ⟨p, hp, hle⟩)
    have hpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
      prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp)
    have hq' : q ≤ 4096 * q.totient := by
      apply le_of_mul_le_mul_right _ hpos
      rw [← Nat.totient_mul_prod_primeFactors, mul_comm 4096, mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    refine ⟨q, 1, by simp, ?_⟩
    rw [Nat.totient_one, mul_one]
    omega

private theorem few_values {q : ℕ} (hq : 10000000 ≤ q) (S : Finset ℕ)
    (hc : ∀ k ∈ S, q.Coprime k)
    (hs : ∀ i ∈ S, ∀ j ∈ S, 10000000 * i ≤ 10000000 * j + q) :
    512 * S.card ≤ q.totient := by
  obtain ⟨d, m, rfl, hd⟩ := choose_modulus hq
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hq
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  let a := S.min' h
  have ha : a ∈ S := S.min'_mem h
  let T := range (d / 10000000 + 2) ×ˢ ((range m).filter m.Coprime)
  have hcard : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => (i / m - a / m, i % m))
    · intro i hi
      have hi' := hs i hi a ha
      have bound : i / m < a / m + d / 10000000 + 2 := by
        apply (Nat.div_lt_iff_lt_mul hm).mpr
        have hu : a < (a / m + 1) * m := by
          rw [add_mul, one_mul, mul_comm (a / m)]
          have ha' := Nat.mod_add_div a m
          have := Nat.mod_lt a hm
          omega
        have hd' : d < (d / 10000000 + 1) * 10000000 := by omega
        nlinarith [Nat.mul_lt_mul_of_pos_right hd' hm]
      have cop := (hc i hi).coprime_dvd_left (dvd_mul_left m d)
      change (i / m - a / m, i % m) ∈ T
      refine mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt i hm), ?_⟩⟩
      exact Nat.Coprime.symm ((Nat.mod_modEq i m).gcd_eq.trans cop.symm.gcd_eq_one)
    · intro i hi j hj e
      have h1 := Nat.div_le_div_right (S.min'_le i hi) (c := m)
      have h2 := Nat.div_le_div_right (S.min'_le j hj) (c := m)
      change a / m ≤ i / m at h1
      change a / m ≤ j / m at h2
      change (i / m - a / m, i % m) = (j / m - a / m, j % m) at e
      have he := Prod.mk.inj e
      have he' : i / m = j / m := by omega
      rw [← Nat.mod_add_div i m, he', he.2, Nat.mod_add_div]
  simp only [T, card_product, card_range, ← Nat.totient_eq_card_coprime] at hcard
  rw [mul_assoc] at hd
  exact (Nat.mul_le_mul_left _ hcard).trans hd

private theorem theta_lower : ∀ᶠ u : ℕ in atTop,
    (u : ℝ) / 2 ≤ Chebyshev.theta ↑(10000000003 * u) - Chebyshev.theta ↑(10000000002 * u) := by
  have hf := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have hp := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  have ht := Chebyshev.theta_isEquivalent_of_primeCounting_isEquivalent
    ((hp.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))).trans (hf.div (hf.log tendsto_id)))
  have he : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / 100000000000 := by
    filter_upwards [ht.isLittleO.bound (show (0 : ℝ) < 1 / 100000000000 by norm_num),
      eventually_ge_atTop 0] with x h hx
    change ‖Chebyshev.theta x - x‖ ≤ _ * ‖x‖ at h
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hx] at h
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop N] with u hu
  have hu0 := u.cast_nonneg (α := ℝ)
  have h₁ := abs_le.mp (hN (10000000002 * u) (by linarith))
  have h₂ := abs_le.mp (hN (10000000003 * u) (by linarith))
  push_cast
  linarith

-- Brun–Titchmarsh with progression length z⁴, weighted by log p.
private theorem class_bound {x y q r z : ℕ} (hz : 10 ≤ z) (hq : 0 < q)
    (hr : q.Coprime r) (hy : y = q * z ^ 4) (hu : x + y ≤ z ^ 64)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ x < p ∧ p ≤ x + y ∧ p ≡ r [MOD q]) :
    (q.totient : ℝ) * (∑ p ∈ P, log p) ≤ 128 * y := by
  have hz' : (10 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hl : 0 < log z := log_pos (by linarith)
  have hq' : (0 : ℝ) < q := by positivity
  have hy' : (0 : ℝ) < y := by rw [hy]; positivity
  have hs : (z : ℝ) ^ 2 = √((y : ℝ) / q) := by
    rw [hy, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hq'.ne',
      show (z : ℝ) ^ 4 = (z ^ 2 : ℝ) ^ 2 by ring, sqrt_sq (by positivity)]
  have hz2 : (1 : ℝ) < (z : ℝ) ^ 2 := by nlinarith
  have hb := Nat.brun_titchmarsh_short_interval (Nat.le_add_left y x) hr hq hz hs hz2
  rw [Nat.add_sub_cancel] at hb
  have herr : (z : ℝ) ^ 2 / (4 * ((z : ℝ) ^ 2) ^ 2) ≤ 1 / log z := by
    rw [div_le_div_iff₀ (by positivity) hl]
    have hle : log z ≤ 4 * (z : ℝ) ^ 2 := by nlinarith [Real.log_le_self hz0.le]
    nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (z : ℝ))]
  have hcount : P.card ≤ (x + y).primeCountingMod q r - x.primeCountingMod q r := by
    unfold Nat.primeCountingMod
    rw [← card_sdiff_of_subset (filter_subset_filter _ (Nat.primesLE_mono (Nat.le_add_right x y)))]
    apply card_le_card
    intro p h
    obtain ⟨hpr, hpx, hpy, hmod⟩ := hp p h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpy, hpr⟩, hmod⟩,
      fun h' => hpx.not_ge (Nat.mem_primesLE.mp (mem_filter.mp h').1).1⟩
  have hlu := log_pos hz2
  have hmain : (q.totient : ℝ) / y * P.card ≤ 2 / log z := by
    apply le_of_mul_le_mul_left _ (log_pos hz2)
    calc
      _ = (q.totient : ℝ) * log ((z : ℝ) ^ 2) / y * P.card := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by positivity)).trans hb
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hlu.le
        rw [show (2 : ℝ) / log z = 1 / log z + 1 / log z by ring]
        gcongr
  have hsum : ∑ p ∈ P, log p ≤ P.card * (64 * log z) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p h
    have hle := (hp p h).2.2.1.trans hu
    have hpos := (hp p h).1.pos
    simpa using (Real.log_le_log (by positivity : (0 : ℝ) < p)
      (show (p : ℝ) ≤ (z : ℝ) ^ 64 by exact_mod_cast hle)).trans_eq (Real.log_pow _ _)
  apply (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg q.totient)).trans
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy' hl] at hmain
  linarith

private theorem approximation {α : ℝ} (h₁ : 999999999 / 1000000000 ≤ α)
    (h₂ : α ≤ 99999999999 / 100000000000) {z : ℕ} (hz : 1000000000000 ≤ z) :
    ∃ a q : ℕ, 10000000 ≤ q ∧ q ≤ z ^ 6 ∧ q.Coprime a ∧
      |α - (a : ℝ) / q| ≤ 1 / ((z : ℝ) ^ 6 * q) := by
  obtain ⟨r, hr, hrz⟩ := Real.exists_rat_abs_sub_le_and_den_le α
    (by positivity : 0 < z ^ 6)
  have hq : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hz' : (1000000000000 : ℝ) ≤ (z : ℝ) ^ 6 := by
    exact_mod_cast hz.trans (Nat.le_self_pow (by decide : 6 ≠ 0) z)
  rw [Nat.cast_pow] at hr
  have hel : |α - (r : ℝ)| ≤ 1 / ((z : ℝ) ^ 6 * r.den) :=
    hr.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have he := hel.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000000000)
    (by nlinarith))
  have hlow : 99999999 / 100000000 < (r : ℝ) := by linarith [(abs_le.mp he).2]
  have hup : (r : ℝ) < 1 := by linarith [(abs_le.mp he).1]
  have hnum : (r.num : ℝ) / r.den = (r : ℝ) := by exact_mod_cast r.num_div_den
  have hn : 0 < r.num := by
    have h : (0 : ℝ) < r.num / (r.den : ℝ) := by linarith
    exact_mod_cast (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < r.den)).mp h
  have hlt : r.num < (r.den : ℤ) := by
    have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < r.den)).mp (hnum.trans_lt hup)
    rw [one_mul] at h
    exact_mod_cast h
  have hgap : (r.num : ℝ) + 1 ≤ r.den := by exact_mod_cast (show r.num + 1 ≤ r.den by omega)
  have hbig : (10000000 : ℝ) ≤ r.den := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < r.den)).mp (hlow.trans_eq hnum.symm)
    linarith
  refine ⟨r.num.natAbs, r.den, by exact_mod_cast hbig, hrz, r.reduced.symm, ?_⟩
  have heq : (r.num.natAbs : ℝ) = r.num := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℝ)) (Int.natAbs_of_nonneg hn.le)
  rwa [heq, hnum]

-- Linearize n / p at x over a block of length q z⁴. Multiplication by q turns the
-- approximate affine relation into a short interval of integer values.
private theorem linearize {n x p a q z k : ℝ}
    (hz : 1000000000000 ≤ z) (hx : z ^ 24 ≤ x) (hn : 0 ≤ n) (hnx : n ≤ x ^ 2)
    (hq : 0 < q) (hqz : q ≤ z ^ 6) (hpx : x ≤ p) (hp : p ≤ x + q * z ^ 4)
    (ha : |n / x ^ 2 - a / q| ≤ 1 / (z ^ 6 * q))
    (hk : |n / p - k| ≤ 1 / 100000000) :
    |(a * p + q * k) - (a * x + q * (n / x))| ≤ q / 20000000 := by
  have hz0 : 1 ≤ z := by linarith
  have hzpos : 0 < z := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hp0 := hx0.trans_le hpx
  have hsq : (p - x) ^ 2 ≤ z ^ 20 := by
    calc
      _ ≤ (z ^ 6 * z ^ 4) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hqz (show 0 ≤ z ^ 4 by positivity)
        exact pow_le_pow_left₀ (sub_nonneg.mpr hpx) (by linarith only [hp, h]) 2
      _ = _ := by ring
  have hb : |(n / x ^ 2 - a / q) * (p - x)| ≤ 1 / 100000000 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hpx)]
    calc
      _ ≤ 1 / (z ^ 6 * q) * (q * z ^ 4) :=
        mul_le_mul ha (by linarith) (by linarith) (by positivity)
      _ = 1 / z ^ 2 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hc : n / x ^ 2 * ((p - x) ^ 2 / p) ≤ 1 / 100000000 := by
    have hm : n / x ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hnx
    apply (mul_le_of_le_one_left (by positivity) hm).trans
    rw [div_le_div_iff₀ hp0 (by norm_num)]
    have hpow : 100000000 * z ^ 20 ≤ z ^ 24 := by
      rw [show z ^ 24 = z ^ 4 * z ^ 20 by ring]
      gcongr
      exact (show 100000000 ≤ z by linarith).trans (le_self_pow₀ hz0 (by decide))
    linarith
  have hi : n / p - n / x + n / x ^ 2 * (p - x) =
      n / x ^ 2 * ((p - x) ^ 2 / p) := by field_simp; ring
  have h0 : 0 ≤ n / x ^ 2 * ((p - x) ^ 2 / p) := by positivity
  have he : |k - n / x + (a / q) * (p - x)| ≤ 1 / 20000000 := by
    rw [abs_le] at hb hk ⊢
    constructor <;> linarith
  rw [show a * p + q * k - (a * x + q * (n / x)) =
      q * (k - n / x + (a / q) * (p - x)) by field_simp; ring,
    abs_mul, abs_of_pos hq, div_eq_mul_one_div q]
  exact mul_le_mul_of_nonneg_left he hq.le

private theorem block_sum {x y a q z : ℕ} (hz : 10 ≤ z) (hq : 10000000 ≤ q)
    (hqx : q ≤ x) (ha : q.Coprime a) (hy : y = q * z ^ 4) (hu : x + y ≤ z ^ 64)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ x < p ∧ p ≤ x + y)
    (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p ≡ a * p [MOD q])
    (c : ℝ) (hc : ∀ p ∈ P, |(f p : ℝ) - c| ≤ q / 20000000) :
    4 * (∑ p ∈ P, log p) ≤ y := by
  have hq0 : 0 < q := by omega
  have hcop (p) (h : p ∈ P) : q.Coprime p :=
    ((hp p h).1.coprime_iff_not_dvd.mpr fun hd =>
      (hqx.trans_lt (hp p h).2.1).not_ge (Nat.le_of_dvd hq0 hd)).symm
  have hcard : 512 * (P.image f).card ≤ q.totient := by
    apply few_values hq
    · intro k hk
      obtain ⟨p, h, rfl⟩ := mem_image.mp hk
      exact Nat.Coprime.symm ((hf p h).gcd_eq.trans (ha.mul_right (hcop p h)).symm.gcd_eq_one)
    · intro i hi j hj
      obtain ⟨p, h, rfl⟩ := mem_image.mp hi
      obtain ⟨r, h', rfl⟩ := mem_image.mp hj
      have hle : (10000000 : ℝ) * f p ≤ 10000000 * f r + q := by
        linarith [(abs_le.mp (hc p h)).2, (abs_le.mp (hc r h')).1]
      exact_mod_cast hle
  have hsum : (q.totient : ℝ) * ∑ p ∈ P, log p ≤ (P.image f).card * (128 * (y : ℝ)) := by
    have hm : ∀ p ∈ P, f p ∈ P.image f := fun p h => mem_image_of_mem f h
    rw [← sum_fiberwise_of_maps_to hm, mul_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
    apply class_bound hz hq0 (hcop r hr) hy hu
    intro p h
    obtain ⟨h, he⟩ := mem_filter.mp h
    exact ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2, Nat.ModEq.cancel_left_of_coprime ha
      ((hf p h).symm.trans (he.symm ▸ hf r hr : f p ≡ a * r [MOD q]))⟩
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  apply le_of_mul_le_mul_left _ ht
  have hcr : (512 : ℝ) * (P.image f).card ≤ q.totient := by exact_mod_cast hcard
  linarith [mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg (α := ℝ) y)]

-- In this interval n / x² is slightly below 1. Its distance from 1 controls both
-- the digit estimate and the denominator of the rational approximation.
private theorem window_bounds {n u x : ℕ} (hu : 10000000000 ≤ u)
    (hlo : (10000000000 * u) ^ 2 ≤ n) (hhi : n < (10000000001 * u) ^ 2)
    (hx : 10000000002 * u ≤ x) (hx' : x ≤ 10000000004 * u) :
    x ≤ n ∧ n < x ^ 2 ∧ 999999999 * x ^ 2 ≤ 1000000000 * n ∧
      100000000000 * n ≤ 99999999999 * x ^ 2 := by
  have h₁ := Nat.pow_le_pow_left hx 2
  have h₂ := Nat.pow_le_pow_left hx' 2
  have h₃ := Nat.le_self_pow (by decide : 2 ≠ 0) u
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem short_interval {n u z x : ℕ} (hd : bernoulliDiffDenominator n ∣ n + 1)
    (hu : 10000000000 ≤ u)
    (hlo : (10000000000 * u) ^ 2 ≤ n) (hhi : n < (10000000001 * u) ^ 2)
    (hz : 1000000000000 ≤ z) (hzu : z ^ 24 ≤ u) (huz : 10000000004 * u ≤ z ^ 64)
    (hx : 10000000002 * u ≤ x) (hx' : x < 10000000003 * u) :
    ∃ y : ℕ, 0 < y ∧ y < u ∧
      4 * (Chebyshev.theta ↑(x + y) - Chebyshev.theta x) ≤ y := by
  obtain ⟨-, hnx, h₁, h₂⟩ := window_bounds hu hlo hhi hx (by omega)
  have hx0 : 0 < x := by omega
  have hx2 : (0 : ℝ) < (x : ℝ) ^ 2 := by positivity
  have hl : 999999999 / 1000000000 ≤ (n : ℝ) / (x : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) hx2, mul_comm (n : ℝ)]
    exact_mod_cast h₁
  have hr : (n : ℝ) / (x : ℝ) ^ 2 ≤ 99999999999 / 100000000000 := by
    rw [div_le_div_iff₀ hx2 (by norm_num), mul_comm (n : ℝ)]
    exact_mod_cast h₂
  obtain ⟨a, q, hq, hqz, ha, happ⟩ := approximation hl hr hz
  have hz1 : 1 < z := by omega
  have hq0 : 0 < q := by omega
  have hzx : z ^ 24 ≤ x := by omega
  have hqx : q ≤ x := hqz.trans ((Nat.pow_le_pow_right hz1.le (by decide)).trans hzx)
  let y := q * z ^ 4
  have hy : 0 < y := by unfold y; positivity
  have hyu : y < u := by
    calc
      y ≤ z ^ 6 * z ^ 4 := Nat.mul_le_mul_right _ hqz
      _ = z ^ 10 := by rw [← pow_add]
      _ < z ^ 24 := Nat.pow_lt_pow_right hz1 (by decide)
      _ ≤ u := hzu
  refine ⟨y, hy, hyu, ?_⟩
  let P := (x + y).primesLE \ x.primesLE
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ x < p ∧ p ≤ x + y := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp h
    obtain ⟨hpy, hpr⟩ := Nat.mem_primesLE.mp h₁
    exact ⟨hpr, lt_of_not_ge fun hle => h₂ (Nat.mem_primesLE.mpr ⟨hle, hpr⟩), hpy⟩
  have hclose (p : ℕ) (h : p ∈ P) :
      ∃ k : ℕ, |(n : ℝ) / p - k| ≤ 1 / 100000000 := by
    obtain ⟨hpr, hpx, hpy⟩ := hp p h
    obtain ⟨hpn, hnp, hnear, -⟩ :=
      window_bounds (x := p) hu hlo hhi (by omega) (by omega)
    apply small_error hd hpr (by omega) hpn (by rwa [← sq])
    exact_mod_cast hnear
  choose! k hk using hclose
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.le_add_right x y))]
  refine block_sum (by omega : 10 ≤ z) hq hqx ha rfl (by omega) P hp
    (fun p => a * p + q * k p) (fun p _ => by simp [Nat.ModEq, Nat.add_mod])
    (a * (x : ℝ) + q * ((n : ℝ) / x)) ?_
  intro p h
  obtain ⟨-, hpx, hpy⟩ := hp p h
  change p ≤ x + q * z ^ 4 at hpy
  push_cast
  exact linearize (by exact_mod_cast hz) (by exact_mod_cast hzx) (by positivity)
    (by exact_mod_cast hnx.le) (by exact_mod_cast hq0) (by exact_mod_cast hqz)
    (by exact_mod_cast hpx.le) (by exact_mod_cast hpy) happ (hk p h)

-- Start at L and take a maximal endpoint satisfying the accumulated upper bound.
-- The last block may cross U, but it still ends strictly before L + 2u.
private theorem theta_contradiction {L U u : ℕ} (hU : U = L + u) (hu : 0 < u)
    (hlower : (u : ℝ) / 2 ≤ Chebyshev.theta U - Chebyshev.theta L)
    (hstep : ∀ x : ℕ, L ≤ x → x < U → ∃ y : ℕ, 0 < y ∧ y < u ∧
      4 * (Chebyshev.theta ↑(x + y) - Chebyshev.theta x) ≤ y) : False := by
  classical
  let S := (range (L + 2 * u)).filter fun x =>
    L ≤ x ∧ 4 * (Chebyshev.theta x - Chebyshev.theta L) ≤ (x : ℝ) - L
  have hS : S.Nonempty :=
    ⟨L, mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl, by simp⟩⟩
  let x := S.max' hS
  obtain ⟨hx, hL, hb⟩ := mem_filter.mp (show x ∈ S from S.max'_mem hS)
  have hx' := mem_range.mp hx
  by_cases h : x < U
  · obtain ⟨y, hy, hyu, hsum⟩ := hstep x hL h
    have hxy : x + y ∈ S := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ?_⟩
      rw [Nat.cast_add] at hsum ⊢
      linarith
    exact (Nat.lt_add_of_pos_right hy).not_ge (S.le_max' (x + y) hxy)
  · have hmono : Chebyshev.theta U ≤ Chebyshev.theta x :=
      Chebyshev.theta_mono (Nat.cast_le.mpr (le_of_not_gt h))
    have hbound : (x : ℝ) < L + 2 * (u : ℝ) := by exact_mod_cast hx'
    linarith

-- Use the integer part of √n / 10¹⁰ as the scale of the interval. Its 24th root
-- gives a block parameter large enough for the sieve and small enough for linearization.
private theorem finite_divisibility :
    {n : ℕ | bernoulliDiffDenominator n ∣ n + 1}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp theta_lower
  let B := max N (1000000000000 ^ 24)
  apply (Set.finite_Iio ((10000000000 * B) ^ 2)).subset
  intro n hd
  change n < (10000000000 * B) ^ 2
  by_contra! hn
  let u := n.sqrt / 10000000000
  have hs : 10000000000 * B ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hBu : B ≤ u := by unfold u; omega
  have hNu := (le_max_left N (1000000000000 ^ 24)).trans hBu
  have hu' := (le_max_right N (1000000000000 ^ 24)).trans hBu
  have hu : 10000000000 ≤ u := by omega
  have hlo : (10000000000 * u) ^ 2 ≤ n :=
    Nat.le_sqrt'.mp (by unfold u; omega)
  have hhi : n < (10000000001 * u) ^ 2 := by
    apply Nat.sqrt_lt'.mp
    unfold u at hu ⊢
    omega
  let z := Nat.nthRoot 24 u
  have hz : 1000000000000 ≤ z := (Nat.le_nthRoot_iff (by decide)).mpr hu'
  have hzu : z ^ 24 ≤ u := Nat.pow_nthRoot_le (.inl (by decide))
  have huz : 10000000004 * u ≤ z ^ 64 := by
    calc
      _ ≤ z * (z + 1) ^ 24 := Nat.mul_le_mul (by omega)
        (Nat.lt_pow_nthRoot_add_one (by decide : 24 ≠ 0) u).le
      _ ≤ z * (z ^ 2) ^ 24 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = z ^ 49 := by rw [← pow_mul, ← pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact theta_contradiction (by omega) (by omega) (hN u hNu)
    (fun _ hx hx' => short_interval hd hu hlo hhi hz hzu huz hx hx')

@[expose] public section

open Polynomial

/-- **Indices with $\mathbb{D}_n = \operatorname{rad}(n + 1)$.** Write $s_p(m)$ for the sum of
the base-$p$ digits of $m$, let $\mathbb{D}_m$ be the product of the primes $p$ with
$s_p(m) \ge p$, and let $\mathbb{D}^\perp_m$ be the product of the primes $p$ with $p \nmid m$
and $s_p(m) \ge p$. Let $\overline{\mathcal{R}}$ be the set of $n \ge 1$ with
$\mathbb{D}_n = \operatorname{rad}(n + 1)$, where $\operatorname{rad}$ denotes the radical. For
every $n \in \overline{\mathcal{R}}$, the number $n + 1$ is not prime; if $n$ is odd then
$\mathbb{D}^\perp_{n+1} = 1$; and if $n$ is even then $n = 2^e$ for some $e \ge 1$. Moreover,
the set $\overline{\mathcal{R}}$ is finite.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Theorem 10
(`jis-2024-24.2.8-thm-10`). -/
public theorem bernoulliDiffDenominator_eq_radical_succ_properties :
    (∀ n : ℕ, 1 ≤ n → bernoulliDiffDenominator n = radical (n + 1) →
      ¬ (n + 1).Prime ∧
      (Odd n → bernoulliDiffDenominatorCoprimePart (n + 1) = 1) ∧
      (Even n → ∃ e, 1 ≤ e ∧ n = 2 ^ e)) ∧
    {n : ℕ | 1 ≤ n ∧ bernoulliDiffDenominator n = radical (n + 1)}.Finite
    := by
  refine ⟨?_, finite_divisibility.subset ?_⟩
  · intro n hn heq
    have hd : bernoulliDiffDenominator n ∣ n + 1 := by
      rw [heq]
      exact radical_dvd_self
    have hcomp : ¬ (n + 1).Prime := by
      intro hp
      have h : n + 1 ∣ bernoulliDiffDenominator n := by
        rw [heq, Nat.radical_eq_prod_primeFactors, hp.primeFactors, prod_singleton]
      rw [bernoulliDiffDenominator, hp.prime.dvd_finsetProd_iff] at h
      obtain ⟨p, hp', hdiv⟩ := h
      obtain ⟨hr, hpr, -⟩ := mem_filter.mp hp'
      exact (mem_range.mp hr).not_ge (Nat.le_of_dvd hpr.pos hdiv)
    obtain ⟨hparity, -, hlcm⟩ := bernoulliDiffDenominator_parity_radical_lcm n hn
    refine ⟨hcomp, ?_, ?_⟩
    · intro ho
      have h3 : 3 ≤ n := by
        by_contra! hlt
        have := Nat.odd_iff.mp ho
        exact hcomp (by rw [show n = 1 by omega]; decide)
      rw [hlcm h3 ho] at hd
      apply (coprime_bernoulliDiffDenominatorCoprimePart_self (n + 1)).eq_one_of_dvd
      refine dvd_trans ?_ (dvd_trans (Nat.dvd_lcm_left _ _) hd)
      unfold bernoulliDiffDenominatorCoprimePart bernoulliDiffDenominator
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      obtain ⟨hr, hpr, -, hs⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hr, hpr, hs⟩
    · intro he
      have he' := Nat.even_iff.mp he
      have ho : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
      obtain ⟨e, heq'⟩ := hparity.mp
        (Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_right hd (Nat.coprime_two_left.mpr ho)))
      refine ⟨e, ?_, heq'⟩
      by_contra! h
      rw [show e = 0 by omega, pow_zero] at heq'
      omega
  · rintro n ⟨-, hn⟩
    change bernoulliDiffDenominator n ∣ n + 1
    rw [hn]
    exact radical_dvd_self

end

end MetaMathlibExt
