/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RemainderSet
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.PrimeSquareTail
import MathlibExt.NumberTheory.RemainderSetBoundsCardLeastPrimeFactorIntervalError


/-!
# Asymptotic bounds for sets of remainders

The remainder-set constant and the asymptotic formula for the remainder count.
The proof uses least-prime-factor interval counts, finite Euler products, a logarithmic
cutoff, and the inverse-prime-square tail estimate.

Source: Omkar Baraskar and Ingrid Vukusic, *Bounds for Sets of Remainders*, Journal of
Integer Sequences 29 (2026), Article 26.1.4, Theorem 1 (`thm:asymp`).
-/

namespace MetaMathlibExt

open Finset Filter Asymptotics

@[expose] public section

/-- **The remainder-set constant.** The remainder-set constant is
$c = \sum_{p} \frac{1}{p(p+1)} \prod_{q < p} \left(1 - \frac{1}{q}\right)$, where $p$ runs
over all primes and, for each $p$, $q$ runs over the primes less than $p$.

Numerically, $c \approx 0.2296$.

Source: Omkar Baraskar and Ingrid Vukusic, *Bounds for Sets of Remainders*, Journal of
Integer Sequences 29 (2026), Article 26.1.4, equation `eq:asymp`. -/
public noncomputable def remainderConstant : ℝ :=
  ∑' p : Nat.Primes, (1 / ((p : ℝ) * ((p : ℝ) + 1))) *
    ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - 1 / (q : ℝ))

private theorem remainder_membership_minFac (n r : ℕ) (hn : 2 ≤ n) :
    r ∈ remainderSet n ↔ r * ((n - r).minFac + 1) < n := by
  constructor
  · intro hr
    obtain ⟨k, hk, hkr⟩ := Finset.mem_image.mp hr
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk0 : 0 < k := by omega
    have hrk : r < k := hkr ▸ Nat.mod_lt n hk0
    have hkn : 2 * k ≤ n := by
      simpa only [Nat.mul_comm] using
        (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hk2
    have hq : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk0).mpr hkn
    have hnq : n = k * (n / k) + r := by
      simpa only [hkr] using (Nat.div_add_mod n k).symm
    have hmr : n - r = k * (n / k) := by omega
    have hpd : (n - r).minFac ≤ n / k :=
      Nat.minFac_le_of_dvd hq ⟨k, by rw [hmr, Nat.mul_comm]⟩
    have hp0 := Nat.minFac_pos (n - r)
    nlinarith
  · intro hr
    have hp0 := Nat.minFac_pos (n - r)
    have hrn : r < n := by nlinarith
    have hm1 : n - r ≠ 1 := by
      intro hm
      rw [hm, Nat.minFac_one] at hr
      omega
    have hp := Nat.minFac_prime hm1
    let k := (n - r) / (n - r).minFac
    have hmk : (n - r).minFac * k = n - r :=
      Nat.mul_div_cancel' (Nat.minFac_dvd (n - r))
    have hnmk : n = (n - r).minFac * k + r := by omega
    have hrk : r < k := by nlinarith
    have hk2 : k ≤ n / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      nlinarith [hp.two_le]
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk2⟩, ?_⟩
    rw [hnmk]
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt hrk]

private noncomputable def primeDensity (p : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ))
private theorem minFac_sieve_iff (m p : ℕ) (hm : m ≠ 1) (hp : p.Prime) :
    m.minFac = p ↔ p ∣ m ∧ ∀ q < p, q.Prime → ¬ q ∣ m := by
  constructor
  · intro h
    refine ⟨h ▸ Nat.minFac_dvd m, ?_⟩
    intro q hq hprime hdvd
    have hle := Nat.minFac_le_of_dvd hprime.two_le hdvd
    omega
  · rintro ⟨hdvd, hsmall⟩
    have hle := Nat.minFac_le_of_dvd hp.two_le hdvd
    by_contra hne
    exact hsmall m.minFac (by omega) (Nat.minFac_prime hm) (Nat.minFac_dvd m)
private theorem sum_primeDensity (y : ℕ) :
    ∑ p ∈ y.primesLE, primeDensity p =
      1 - ∏ p ∈ y.primesLE, (1 - 1 / (p : ℝ)) := by
  have h := prod_one_sub_ordered y.primesLE (fun p => 1 / (p : ℝ))
  have hsum : (∑ p ∈ y.primesLE, 1 / (p : ℝ) *
      ∏ q ∈ y.primesLE with q < p, (1 - 1 / (q : ℝ))) =
      ∑ p ∈ y.primesLE, primeDensity p := by
    apply sum_congr rfl
    intro p hp
    have hset : y.primesLE.filter (· < p) = (range p).filter Nat.Prime := by
      ext q
      simp only [mem_filter, Nat.mem_primesLE, mem_range]
      have := (Nat.mem_primesLE.mp hp).1
      constructor
      · rintro ⟨⟨_, hprime⟩, hqp⟩
        exact ⟨hqp, hprime⟩
      · rintro ⟨hqp, hprime⟩
        exact ⟨⟨by omega, hprime⟩, hqp⟩
    rw [hset]
    rfl
  rw [hsum] at h
  linarith
private theorem rough_interval_error (a t y : ℕ) (ha : 0 < a) :
    |(((Icc (a + 1) (a + t)).filter (fun m => y < m.minFac)).card : ℝ) -
      t * ∏ p ∈ y.primesLE, (1 - 1 / (p : ℝ))| ≤ (y + 1) * (2 : ℝ) ^ y := by
  let s := Icc (a + 1) (a + t)
  have hcard : ((s.filter (fun m => y < m.minFac)).card : ℝ) +
      ∑ p ∈ y.primesLE, ((s.filter (fun m => m.minFac = p)).card : ℝ) = t := by
    have hsum := sum_card_fiberwise_eq_card_filter s y.primesLE Nat.minFac
    have hset : s.filter (fun m => m.minFac ∈ y.primesLE) =
        s.filter (fun m => ¬ y < m.minFac) := by
      apply filter_congr
      intro m hm
      have hm1 : m ≠ 1 := by have := (mem_Icc.mp hm).1; omega
      simp only [Nat.mem_primesLE, Nat.minFac_prime hm1, and_true, not_lt]
    rw [hset] at hsum
    have hc := card_filter_add_card_filter_not (s := s) (fun m => y < m.minFac)
    rw [← hsum] at hc
    have hc' : s.card = t := by dsimp [s]; simp
    rw [hc'] at hc
    exact_mod_cast hc
  have herror (p : ℕ) (hp : p ∈ y.primesLE) :
      |((s.filter (fun m => m.minFac = p)).card : ℝ) - t * primeDensity p| ≤
        (2 : ℝ) ^ y := by
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hset : s.filter (fun m => m.minFac = p) = s.filter
        (fun m => p ∣ m ∧ ∀ q < p, q.Prime → ¬ q ∣ m) := by
      apply filter_congr
      intro m hm
      apply minFac_sieve_iff m p (by have := (mem_Icc.mp hm).1; omega) hprime
    rw [hset]
    have h := MetaMathlibExt.card_leastPrimeFactor_interval_error (a := a) (t := t) hprime
    have hcount : (p - 1).primeCounting ≤ p := by
      simpa only [Nat.primeCounting, Nat.primeCounting',
        Nat.sub_add_cancel (by have := hprime.two_le; omega : 1 ≤ p)] using
        (Nat.count_le (p := Nat.Prime) (n := p))
    have hle' : (p - 1).primeCounting ≤ y :=
      hcount.trans (Nat.mem_primesLE.mp hp).1
    have hpow : (2 : ℝ) ^ (p - 1).primeCounting ≤ (2 : ℝ) ^ y :=
      pow_le_pow_right₀ (by norm_num) hle'
    change |((s.filter (fun m => p ∣ m ∧ ∀ q < p, q.Prime → ¬ q ∣ m)).card : ℝ) -
      t * (1 / (p : ℝ) * ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ)))| ≤ _
    have hb : |((s.filter (fun m => p ∣ m ∧ ∀ q < p, q.Prime → ¬ q ∣ m)).card : ℝ) -
        t * (1 / (p : ℝ) * ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ)))| ≤
        (2 : ℝ) ^ (p - 1).primeCounting := by
      simpa only [mul_assoc] using h
    exact hb.trans hpow
  have heq : ((s.filter (fun m => y < m.minFac)).card : ℝ) -
      t * ∏ p ∈ y.primesLE, (1 - 1 / (p : ℝ)) =
      -∑ p ∈ y.primesLE, (((s.filter (fun m => m.minFac = p)).card : ℝ) -
        t * primeDensity p) := by
    rw [sum_sub_distrib, ← mul_sum, sum_primeDensity]
    linarith
  rw [heq, abs_neg]
  calc
    _ ≤ ∑ p ∈ y.primesLE, |((s.filter (fun m => m.minFac = p)).card : ℝ) -
        t * primeDensity p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ y.primesLE, (2 : ℝ) ^ y := sum_le_sum herror
    _ ≤ (y + 1) * (2 : ℝ) ^ y := by
      simp only [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
      gcongr
      exact_mod_cast (Nat.count_le (p := Nat.Prime) (n := y + 1))

private theorem prime_product_le_inv_log (y : ℕ) (hy : 1 ≤ y) :
    ∏ p ∈ (range (y + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      1 / Real.log (y + 1) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hp (p : ℕ) (h : p.Prime) : (p : ℝ)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast h.one_lt
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} h => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact hp p h) (y + 1)
  let e : {m // m ∈ Icc 1 y} ↪ (y + 1).smoothNumbers :=
    { toFun := fun m => ⟨m, Nat.mem_smoothNumbers_of_lt
        (by have := (mem_Icc.mp m.property).1; omega)
        (by have := (mem_Icc.mp m.property).2; omega)⟩
      inj' := by
        intro a b h
        exact Subtype.ext (congrArg (fun x : (y + 1).smoothNumbers => (x : ℕ)) h) }
  have hsum := Summable.sum_le_tsum ((Icc 1 y).attach.map e)
    (fun m _ => by change 0 ≤ ((m : ℕ) : ℝ)⁻¹; positivity) hs.1.of_norm
  have heq : (∑ m ∈ (Icc 1 y).attach.map e, f (m : ℕ)) = (harmonic y : ℝ) := by
    rw [sum_map]
    change (∑ m ∈ (Icc 1 y).attach, ((m : ℕ) : ℝ)⁻¹) = (harmonic y : ℝ)
    rw [sum_attach (Icc 1 y) (fun m : ℕ => (m : ℝ)⁻¹), harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [heq, hs.2.tsum_eq] at hsum
  change (harmonic y : ℝ) ≤ ∏ p ∈ (range (y + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹
    at hsum
  rw [prod_inv_distrib] at hsum
  have hE : 0 < ∏ p ∈ (range (y + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    apply prod_pos
    intro p h
    exact sub_pos.mpr (hp p (mem_filter.mp h).2)
  have hlog : 0 < Real.log (y + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < y + 1))
  have hh : Real.log (y + 1) ≤ (harmonic y : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic y
  have hbound := hh.trans hsum
  rw [inv_eq_one_div, le_div_iff₀ hE] at hbound
  simp only [one_div]
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hlog).mpr
  simpa only [mul_comm] using hbound

private theorem ratio_limit_of_error (f : ℕ → ℝ) (c : ℝ)
    (h : (fun n => f n - c * n) =O[atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log n * Real.log (Real.log n)))) :
    Tendsto (fun n : ℕ => f n / n) atTop (nhds c) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogs : Tendsto (fun n : ℕ => Real.log n * Real.log (Real.log n)) atTop atTop :=
    hlog.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hlog)
  have hinv : Tendsto (fun n : ℕ => (Real.log n * Real.log (Real.log n))⁻¹)
      atTop (nhds 0) := tendsto_inv_atTop_zero.comp hlogs
  have hsmall : (fun n : ℕ => (n : ℝ) / (Real.log n * Real.log (Real.log n)))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply (isLittleO_iff_tendsto' (Eventually.of_forall fun n hn => by simp [hn])).2
    apply hinv.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_eq_mul_inv, mul_right_comm, hn0]
  have hz := (h.trans_isLittleO hsmall).tendsto_div_nhds_zero
  have hsum : Tendsto (fun n : ℕ => (f n - c * n) / n + c) atTop (nhds c) := by
    simpa only [zero_add] using hz.add_const c
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  exact sub_add_cancel _ _

private def remainderPrimeCell (n p : ℕ) : Finset ℕ :=
  (Icc (n - (n - 1) / (p + 1)) n).filter (fun m => m.minFac = p)

private theorem remainder_fiber_card (n p : ℕ) (hn : 2 ≤ n) :
    ((remainderSet n).filter (fun r => (n - r).minFac = p)).card =
      (remainderPrimeCell n p).card := by
  have hbound (r : ℕ) : r * (p + 1) < n ↔ r ≤ (n - 1) / (p + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p + 1)]
    omega
  have hquot : (n - 1) / (p + 1) < n :=
    (Nat.div_le_self _ _).trans_lt (by omega)
  apply card_bij (fun r _ => n - r)
  · intro r hr
    obtain ⟨hr, hfac⟩ := mem_filter.mp hr
    have hmem := (remainder_membership_minFac n r hn).mp hr
    rw [hfac, hbound] at hmem
    have hrn : r < n := hmem.trans_lt hquot
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hfac⟩
  · intro r hr s hs heq
    have hmemr := (remainder_membership_minFac n r hn).mp (mem_filter.mp hr).1
    have hmems := (remainder_membership_minFac n s hn).mp (mem_filter.mp hs).1
    have hpr := Nat.minFac_pos (n - r)
    have hps := Nat.minFac_pos (n - s)
    have hrn : r < n := by nlinarith
    have hsn : s < n := by nlinarith
    omega
  · intro m hm
    obtain ⟨hmi, hfac⟩ := mem_filter.mp hm
    obtain ⟨hml, hmn⟩ := mem_Icc.mp hmi
    have heq : n - (n - m) = m := by omega
    refine ⟨n - m, mem_filter.mpr ⟨?_, by rwa [heq]⟩, heq⟩
    apply (remainder_membership_minFac n (n - m) hn).mpr
    rw [heq, hfac, hbound]
    omega

private theorem remainder_small_count (n y : ℕ) (hn : 2 ≤ n) :
    ((remainderSet n).filter (fun r => (n - r).minFac ≤ y)).card =
      ∑ p ∈ y.primesLE, (remainderPrimeCell n p).card := by
  have hset : (remainderSet n).filter (fun r => (n - r).minFac ∈ y.primesLE) =
      (remainderSet n).filter (fun r => (n - r).minFac ≤ y) := by
    apply filter_congr
    intro r hr
    have hmem := (remainder_membership_minFac n r hn).mp hr
    have hp0 := Nat.minFac_pos (n - r)
    have hrn : r < n := by nlinarith
    have hm1 : n - r ≠ 1 := by
      intro h
      rw [h, Nat.minFac_one] at hmem
      omega
    simp only [Nat.mem_primesLE, Nat.minFac_prime hm1, and_true]
  rw [← hset, ← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro p hp
  exact remainder_fiber_card n p hn

private theorem remainder_large_count_le (n y : ℕ) (hn : 2 ≤ n) :
    ((remainderSet n).filter (fun r => y < (n - r).minFac)).card ≤
      (((Icc (n - (n - 1) / (y + 1)) n).filter
        (fun m => y < m.minFac)).card) := by
  apply card_le_card_of_injOn (fun r => n - r)
  · intro r hr
    obtain ⟨hr, hfac⟩ := mem_filter.mp hr
    have hmem := (remainder_membership_minFac n r hn).mp hr
    have hp0 := Nat.minFac_pos (n - r)
    have hrn : r < n := by nlinarith
    have hmul : r * (y + 1) < n :=
      (Nat.mul_le_mul_left r (by omega : y + 1 ≤ (n - r).minFac + 1)).trans_lt hmem
    have hrq : r ≤ (n - 1) / (y + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < y + 1)).mpr
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hfac⟩
    · change n - (n - 1) / (y + 1) ≤ n - r
      omega
    · change n - r ≤ n
      omega
  · intro r hr s hs heq
    have hmemr := (remainder_membership_minFac n r hn).mp (mem_filter.mp hr).1
    have hmems := (remainder_membership_minFac n s hn).mp (mem_filter.mp hs).1
    have hpr := Nat.minFac_pos (n - r)
    have hps := Nat.minFac_pos (n - s)
    have hrn : r < n := by nlinarith
    have hsn : s < n := by nlinarith
    change n - r = n - s at heq
    omega

private theorem primeDensity_bounds (p : ℕ) :
    0 ≤ primeDensity p ∧ primeDensity p ≤ 1 / (p : ℝ) := by
  have hprod0 : 0 ≤ ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ)) := by
    apply prod_nonneg
    intro q hq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.one_lt
    simpa only [one_div] using sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hq1).le
  have hprod1 : ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ)) ≤ 1 := by
    apply prod_le_one₀
    · intro q hq
      have hq1 : (1 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.one_lt
      simpa only [one_div] using sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hq1).le
    · intro q _
      have : 0 ≤ (1 : ℝ) / q := by positivity
      linarith
  dsimp [primeDensity]
  exact ⟨mul_nonneg (by positivity) hprod0, mul_le_of_le_one_right (by positivity) hprod1⟩

private noncomputable def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then primeDensity p / (p + 1) else 0

private theorem primeWeight_bounds (p : ℕ) :
    0 ≤ primeWeight p ∧ primeWeight p ≤ 1 / (p : ℝ) ^ 2 := by
  by_cases hp : p.Prime
  · rw [primeWeight, ite_eq_left hp]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hb := primeDensity_bounds p
    refine ⟨div_nonneg hb.1 (by positivity), ?_⟩
    calc
      _ ≤ (1 / (p : ℝ)) / (p + 1) := div_le_div_of_nonneg_right hb.2 (by positivity)
      _ ≤ (1 / (p : ℝ)) / p := by gcongr; linarith
      _ = _ := by ring
  · simp only [primeWeight, ite_eq_right hp]
    exact ⟨le_rfl, by positivity⟩

private theorem summable_primeWeight : Summable primeWeight := by
  apply Summable.of_nonneg_of_le (fun p => (primeWeight_bounds p).1)
    (fun p => (primeWeight_bounds p).2)
  simpa only [one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))

private theorem remainderConstant_eq_tsum : remainderConstant = ∑' p : ℕ, primeWeight p := by
  rw [remainderConstant]
  change (∑' p : {p : ℕ // p.Prime},
    (fun p : ℕ => 1 / ((p : ℝ) * (p + 1)) *
      ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ))) p) = _
  erw [_root_.tsum_subtype {p : ℕ | p.Prime} (fun p : ℕ =>
    1 / ((p : ℝ) * (p + 1)) *
      ∏ q ∈ (range p).filter Nat.Prime, (1 - 1 / (q : ℝ)))]
  apply tsum_congr
  intro p
  simp only [Set.indicator, Set.mem_ofPred_eq, primeWeight]
  split_ifs
  · simp only [primeDensity, div_eq_mul_inv, mul_inv_rev]
    ring
  · rfl

private theorem remainderConstant_tail_le (y : ℕ) :
    |remainderConstant - ∑ p ∈ y.primesLE, primeWeight p| ≤
      ∑' p : {p : ℕ // p.Prime ∧ y < p}, (1 : ℝ) / (p : ℕ) ^ 2 := by
  have hs := summable_primeWeight.sum_add_tsum_subtype_compl y.primesLE
  rw [← remainderConstant_eq_tsum] at hs
  have ht0 : 0 ≤ ∑' p : {p : ℕ // p ∉ y.primesLE}, primeWeight p :=
    tsum_nonneg fun p => (primeWeight_bounds p).1
  have heq : remainderConstant - ∑ p ∈ y.primesLE, primeWeight p =
      ∑' p : {p : ℕ // p ∉ y.primesLE}, primeWeight p := by linarith
  rw [heq, abs_of_nonneg ht0]
  let g : ℕ → ℝ := fun p => if p.Prime then 1 / (p : ℝ) ^ 2 else 0
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le (fun p => by dsimp [g]; split_ifs <;> positivity)
      (fun p => by dsimp [g]; split_ifs <;> first | exact le_rfl | positivity)
    simpa only [one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  have hle : (∑' p : {p : ℕ // p ∉ y.primesLE}, primeWeight p) ≤
      ∑' p : {p : ℕ // p ∉ y.primesLE}, g p := by
    apply Summable.tsum_le_tsum _ (summable_primeWeight.subtype _) (hg.subtype _)
    intro p
    simp only [Function.comp_apply]
    by_cases hp : (p : ℕ).Prime
    · simpa only [g, ite_eq_left hp] using (primeWeight_bounds p).2
    · simp only [primeWeight, g, ite_eq_right hp, le_refl]
  refine hle.trans_eq ?_
  erw [_root_.tsum_subtype {p : ℕ | p ∉ y.primesLE} g,
    _root_.tsum_subtype {p : ℕ | p.Prime ∧ y < p} (fun p : ℕ => 1 / (p : ℝ) ^ 2)]
  apply tsum_congr
  intro p
  by_cases hp : p.Prime <;> by_cases hy : y < p <;>
    simp [g, Set.indicator, Nat.mem_primesLE, hp, hy, not_lt.mp, not_le.mpr]

private theorem cell_interval_error (n p : ℕ) (hn : 2 ≤ n) (hp : p.Prime) :
    |((remainderPrimeCell n p).card : ℝ) - n * primeWeight p| ≤ (2 : ℝ) ^ p + 1 := by
  let q := (n - 1) / (p + 1)
  let t := q + 1
  let a := n - t
  have hq : q < n - 1 := by
    dsimp [q]
    exact Nat.div_lt_self (by omega : 0 < n - 1)
      (by have := hp.two_le; omega : 1 < p + 1)
  have ht : 0 < t := Nat.succ_pos q
  have htn : t ≤ n := by change q + 1 ≤ n; omega
  have ha : 0 < a := by change 0 < n - (q + 1); omega
  have hat : a + t = n := by dsimp [a]; omega
  have hat' : a + 1 = n - q := by change n - (q + 1) + 1 = n - q; omega
  have hcell : remainderPrimeCell n p = (Icc (a + 1) (a + t)).filter
      (fun m => p ∣ m ∧ ∀ r < p, r.Prime → ¬ r ∣ m) := by
    rw [hat, hat']
    apply filter_congr
    intro m hm
    exact minFac_sieve_iff m p (by have := (mem_Icc.mp hm).1; omega) hp
  have hbase := card_leastPrimeFactor_interval_error (a := a) (t := t) hp
  have hcount : (p - 1).primeCounting ≤ p := by
    simpa only [Nat.primeCounting, Nat.primeCounting',
      Nat.sub_add_cancel (by have := hp.two_le; omega : 1 ≤ p)] using
      (Nat.count_le (p := Nat.Prime) (n := p))
  have herr : |((remainderPrimeCell n p).card : ℝ) - t * primeDensity p| ≤ (2 : ℝ) ^ p := by
    rw [hcell]
    exact (show |(((Icc (a + 1) (a + t)).filter
      (fun m => p ∣ m ∧ ∀ r < p, r.Prime → ¬ r ∣ m)).card : ℝ) - t * primeDensity p| ≤
        (2 : ℝ) ^ (p - 1).primeCounting from by
      simpa only [primeDensity, mul_assoc] using hbase).trans
        (pow_le_pow_right₀ (by norm_num) hcount)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hqt : (q : ℝ) * (p + 1) ≤ n := by
    have h := Nat.div_mul_le_self (n - 1) (p + 1)
    have h' : q * (p + 1) ≤ n := h.trans (Nat.sub_le n 1)
    exact_mod_cast h'
  have hnqt : (n : ℝ) ≤ t * (p + 1) := by
    have h := Nat.lt_mul_div_succ (n - 1) (by omega : 0 < p + 1)
    have h' : n ≤ (q + 1) * (p + 1) := by
      have h'' : n - 1 < (q + 1) * (p + 1) := by
        simpa only [q, Nat.mul_comm] using h
      omega
    exact_mod_cast h'
  have htq : (t : ℝ) = q + 1 := by dsimp [t]; push_cast; rfl
  have hround : 0 ≤ (t : ℝ) - n / (p + 1) ∧ (t : ℝ) - n / (p + 1) ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ hp1).mpr hnqt)
    · have hqle := (le_div_iff₀ hp1).mpr hqt
      linarith
  have hd := primeDensity_bounds p
  have hd1 : primeDensity p ≤ 1 := hd.2.trans (by
    rw [div_le_one hp0]
    exact_mod_cast hp.one_lt.le)
  have hround' : |t * primeDensity p - n * primeWeight p| ≤ 1 := by
    rw [primeWeight, ite_eq_left hp]
    have heq : (t : ℝ) * primeDensity p - n * (primeDensity p / (p + 1)) =
        ((t : ℝ) - n / (p + 1)) * primeDensity p := by ring
    rw [heq, abs_of_nonneg (mul_nonneg hround.1 hd.1)]
    exact (mul_le_mul_of_nonneg_right hround.2 hd.1).trans (by simpa using hd1)
  calc
    _ ≤ |((remainderPrimeCell n p).card : ℝ) - t * primeDensity p| +
        |t * primeDensity p - n * primeWeight p| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add herr hround'

private theorem remainder_finite_error (n y : ℕ) (hn : 2 ≤ n) (hy : 1 ≤ y) :
    |(remainderCount n : ℝ) - remainderConstant * n| ≤
      (y + 1) * ((2 : ℝ) ^ y + 1) +
      ((n : ℝ) / (y + 1) + 1) / Real.log (y + 1) +
      (y + 1) * (2 : ℝ) ^ y +
      n * ∑' p : {p : ℕ // p.Prime ∧ y < p}, (1 : ℝ) / (p : ℕ) ^ 2 := by
  let small := ((remainderSet n).filter (fun r => (n - r).minFac ≤ y)).card
  let large := ((remainderSet n).filter (fun r => y < (n - r).minFac)).card
  let M := ∑ p ∈ y.primesLE, primeWeight p
  have hcount : (remainderCount n : ℝ) = small + large := by
    have h := card_filter_add_card_filter_not (s := remainderSet n)
      (fun r => (n - r).minFac ≤ y)
    simp only [not_le] at h
    exact_mod_cast h.symm
  have hsmall : |(small : ℝ) - n * M| ≤ (y + 1) * ((2 : ℝ) ^ y + 1) := by
    have h := remainder_small_count n y hn
    have hc : (small : ℝ) = ∑ p ∈ y.primesLE, ((remainderPrimeCell n p).card : ℝ) := by
      exact_mod_cast h
    rw [hc]
    change |(∑ p ∈ y.primesLE, ((remainderPrimeCell n p).card : ℝ)) -
      n * (∑ p ∈ y.primesLE, primeWeight p)| ≤ _
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ y.primesLE, |((remainderPrimeCell n p).card : ℝ) - n * primeWeight p| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ y.primesLE, ((2 : ℝ) ^ y + 1) := by
        apply sum_le_sum
        intro p hp
        have hcell := cell_interval_error n p hn (Nat.mem_primesLE.mp hp).2
        have hpow : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ y :=
          pow_le_pow_right₀ (by norm_num) (Nat.mem_primesLE.mp hp).1
        linarith
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
        gcongr
        exact_mod_cast (Nat.count_le (p := Nat.Prime) (n := y + 1))
  let q := (n - 1) / (y + 1)
  let t := q + 1
  let a := n - t
  have hq : q < n - 1 := Nat.div_lt_self (by omega : 0 < n - 1) (by omega : 1 < y + 1)
  have ht : 0 < t := Nat.succ_pos q
  have htn : t ≤ n := by change q + 1 ≤ n; omega
  have ha : 0 < a := by change 0 < n - (q + 1); omega
  have hat : a + t = n := by dsimp [a]; omega
  have hat' : a + 1 = n - q := by change n - (q + 1) + 1 = n - q; omega
  have hrough := rough_interval_error a t y ha
  have hlarge := remainder_large_count_le n y hn
  change large ≤ ((Icc (n - q) n).filter (fun m => y < m.minFac)).card at hlarge
  conv_rhs at hlarge => rw [← hat', ← hat]
  have hlarge' : (large : ℝ) ≤
      t * ∏ p ∈ y.primesLE, (1 - 1 / (p : ℝ)) + (y + 1) * (2 : ℝ) ^ y := by
    have hle : (large : ℝ) ≤
        (((Icc (a + 1) (a + t)).filter (fun m => y < m.minFac)).card : ℝ) := by
      exact_mod_cast hlarge
    exact hle.trans (by linarith [(abs_le.mp hrough).2])
  have htle : (t : ℝ) ≤ (n : ℝ) / (y + 1) + 1 := by
    have h : q * (y + 1) ≤ n := (Nat.div_mul_le_self (n - 1) (y + 1)).trans (Nat.sub_le n 1)
    have h' : (q : ℝ) * (y + 1) ≤ n := by exact_mod_cast h
    have hd := (le_div_iff₀ (by positivity : (0 : ℝ) < y + 1)).mpr h'
    change ((q + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  have hE : ∏ p ∈ y.primesLE, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log (y + 1) :=
    prime_product_le_inv_log y hy
  have hlog : 0 < Real.log (y + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < y + 1))
  have hlarge'' : (large : ℝ) ≤ ((n : ℝ) / (y + 1) + 1) / Real.log (y + 1) +
      (y + 1) * (2 : ℝ) ^ y := by
    apply hlarge'.trans
    gcongr
    calc
      _ ≤ t * (1 / Real.log (y + 1)) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ ((n : ℝ) / (y + 1) + 1) * (1 / Real.log (y + 1)) := by gcongr
      _ = _ := by ring
  have htail := remainderConstant_tail_le y
  calc
    _ = |(small : ℝ) + large - n * remainderConstant| := by rw [hcount]; congr 1; ring
    _ ≤ |(small : ℝ) - n * M| + large + n * |remainderConstant - M| := by
      have h := abs_add_le ((small : ℝ) - n * M) (large : ℝ)
      have h' := abs_sub_le ((small : ℝ) + large) (n * M) (n * remainderConstant)
      have heq : |(n : ℝ) * M - n * remainderConstant| =
          n * |remainderConstant - M| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm M]
      rw [heq] at h'
      have hx : ((small : ℝ) - n * M) + large = small + large - n * M := by ring
      rw [hx] at h
      rw [show |(large : ℝ)| = (large : ℝ) from abs_of_nonneg (Nat.cast_nonneg large)] at h
      linarith
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)
      linarith

private theorem logarithmic_cutoff_bounds (n y : ℕ) (hn : 2 ≤ n)
    (hL : 32 ≤ Real.log n) (hLL : 2 ≤ Real.log (Real.log n))
    (hLL' : 2 * Real.log 16 ≤ Real.log (Real.log n))
    (hy : Real.log n / 16 ≤ y) (hy' : (y : ℝ) ≤ Real.log n / 8)
    (hlog2 : (Real.log n) ^ 2 ≤ n)
    (hlog3 : (Real.log n) ^ 3 ≤ (1 / 4 : ℝ) * Real.sqrt n) :
    (y + 1) * ((2 : ℝ) ^ y + 1) ≤ (n : ℝ) / (Real.log n * Real.log (Real.log n)) ∧
    ((n : ℝ) / (y + 1) + 1) / Real.log (y + 1) ≤
      33 * ((n : ℝ) / (Real.log n * Real.log (Real.log n))) ∧
    (n : ℝ) / ((y : ℝ) * Real.log y) ≤
      32 * ((n : ℝ) / (Real.log n * Real.log (Real.log n))) := by
  let L := Real.log n
  let LL := Real.log L
  let R := (n : ℝ) / (L * LL)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hLL0 : 0 < LL := by dsimp [LL, L]; linarith
  have hy0 : (0 : ℝ) < y := by dsimp [L] at hL0; linarith
  have hlogy : LL / 2 ≤ Real.log y := by
    have h := Real.log_le_log (div_pos hL0 (by norm_num)) hy
    rw [Real.log_div hL0.ne' (by norm_num : (16 : ℝ) ≠ 0)] at h
    change LL - Real.log 16 ≤ Real.log y at h
    change 2 * Real.log 16 ≤ LL at hLL'
    linarith
  have hlogy0 : 0 < Real.log y := by linarith
  have hLLle : LL ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hden : 0 < L * LL := mul_pos hL0 hLL0
  have hR1 : 1 ≤ R := by
    apply (le_div_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left hLLle hL0.le
    change L ^ 2 ≤ (n : ℝ) at hlog2
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt : 1 ≤ Real.sqrt n := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
    have hnn : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hpow : (2 : ℝ) ^ y ≤ Real.sqrt n := by
    apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hn0)).mp
    rw [Real.log_pow, Real.log_sqrt (Nat.cast_nonneg n)]
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg y)
    linarith
  have hy1 : (y : ℝ) + 1 ≤ L := by change (y : ℝ) ≤ L / 8 at hy'; dsimp [L]; linarith
  have hK : ((y : ℝ) + 1) * ((2 : ℝ) ^ y + 1) ≤ 2 * L * Real.sqrt n := by
    have h := mul_le_mul hy1 (add_le_add_right hpow 1) (by positivity) hL0.le
    nlinarith
  have hKR : ((y : ℝ) + 1) * ((2 : ℝ) ^ y + 1) ≤ R := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (2 * L * Real.sqrt n) * (L * LL) := by gcongr
      _ = (2 * L ^ 2 * Real.sqrt n) * LL := by ring
      _ ≤ (2 * L ^ 2 * Real.sqrt n) * L :=
        mul_le_mul_of_nonneg_left hLLle (by positivity)
      _ = 2 * L ^ 3 * Real.sqrt n := by ring
      _ ≤ (n : ℝ) := by
        have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
        change L ^ 3 ≤ (1 / 4 : ℝ) * Real.sqrt n at hlog3
        nlinarith [mul_le_mul_of_nonneg_right hlog3 (Real.sqrt_nonneg (n : ℝ))]
  have hprod : L * LL / 32 ≤ (y : ℝ) * Real.log y := by
    calc
      _ = (L / 16) * (LL / 2) := by ring
      _ ≤ _ := mul_le_mul hy hlogy (by positivity) (by positivity)
  have htail : (n : ℝ) / ((y : ℝ) * Real.log y) ≤ 32 * R := calc
    _ ≤ (n : ℝ) / (L * LL / 32) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hprod
    _ = _ := by dsimp [R]; ring
  have hlogy' : Real.log y ≤ Real.log ((y : ℝ) + 1) :=
    Real.log_le_log hy0 (by linarith)
  have hlogy1 : 1 ≤ Real.log ((y : ℝ) + 1) := by
    change 2 ≤ LL at hLL
    linarith
  have hA : ((n : ℝ) / (y + 1) + 1) / Real.log (y + 1) ≤ 33 * R := calc
    _ = (n : ℝ) / (((y : ℝ) + 1) * Real.log (y + 1)) + 1 / Real.log (y + 1) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (n : ℝ) / ((y : ℝ) * Real.log y) + 1 := by
      apply add_le_add
      · apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) (mul_pos hy0 hlogy0)
        exact mul_le_mul (by linarith) hlogy' hlogy0.le (by linarith)
      · exact (div_le_one (by linarith)).mpr hlogy1
    _ ≤ 33 * R := by linarith
  exact ⟨hKR, hA, htail⟩

private theorem remainder_error_isBigO :
    (fun n : ℕ => (remainderCount n : ℝ) - remainderConstant * n) =O[atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log n * Real.log (Real.log n))) := by
  let y : ℕ → ℕ := fun n => ⌊Real.log n / 8⌋₊
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hyTop : Tendsto y atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [hlog.eventually (eventually_ge_atTop (8 * (k : ℝ)))] with n hn
    apply (Nat.le_floor_iff (by positivity)).mpr
    linarith
  have hsquare : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 2 ≤ n := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.bound one_pos] with n hn
    simpa only [Function.comp_apply, id_eq, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul] using hn
  have hcube : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 3 ≤ (1 / 4 : ℝ) * Real.sqrt n := by
    have hreal : (fun x : ℝ => (Real.log x) ^ 3) =o[atTop]
        (fun x : ℝ => Real.sqrt x) := by
      convert isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ)) using 1
      · ext x
        norm_num [Real.rpow_natCast]
      · ext x
        rw [Real.sqrt_eq_rpow]
    have h := hreal.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.bound (by norm_num : 0 < (1 / 4 : ℝ))] with n hn
    simpa only [Function.comp_apply, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) 3),
      Real.norm_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using hn
  obtain ⟨C, hC, ht⟩ := (tsum_inv_sq_primes_gt_isBigO.comp_tendsto hyTop).exists_pos
  apply IsBigO.of_bound (35 + 32 * C)
  filter_upwards [eventually_ge_atTop 2, hyTop.eventually (eventually_ge_atTop 2),
    hlog.eventually (eventually_ge_atTop 32),
    hloglog.eventually (eventually_ge_atTop 2),
    hloglog.eventually (eventually_ge_atTop (2 * Real.log 16)),
    hsquare, hcube, ht.bound] with n hn hy2 hL hLL hLL' hs hc ht
  have hylo : Real.log n / 16 ≤ y n := by
    have h := Nat.lt_floor_add_one (Real.log n / 8)
    change Real.log n / 8 < (y n : ℝ) + 1 at h
    linarith
  have hyhi : (y n : ℝ) ≤ Real.log n / 8 := Nat.floor_le (by positivity)
  have hb := logarithmic_cutoff_bounds n (y n) hn hL hLL hLL' hylo hyhi hs hc
  have hf := remainder_finite_error n (y n) hn (by omega)
  have hypos : (0 : ℝ) < y n := by exact_mod_cast (by omega : 0 < y n)
  have hlogy : 0 < Real.log (y n) := Real.log_pos (by exact_mod_cast (by omega : 1 < y n))
  simp only [Function.comp_apply] at ht
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity),
    Real.norm_of_nonneg (by positivity)] at ht
  have htail : (n : ℝ) *
      (∑' p : {p : ℕ // p.Prime ∧ y n < p}, (1 : ℝ) / (p : ℕ) ^ 2) ≤
      32 * C * ((n : ℝ) / (Real.log n * Real.log (Real.log n))) := calc
    _ ≤ (n : ℝ) * (C * (1 / ((y n : ℝ) * Real.log (y n)))) :=
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    _ = C * ((n : ℝ) / ((y n : ℝ) * Real.log (y n))) := by ring
    _ ≤ C * (32 * ((n : ℝ) / (Real.log n * Real.log (Real.log n)))) :=
      mul_le_mul_of_nonneg_left hb.2.2 hC.le
    _ = _ := by ring
  have hthird : ((y n : ℝ) + 1) * (2 : ℝ) ^ y n ≤
      ((y n : ℝ) + 1) * ((2 : ℝ) ^ y n + 1) := by gcongr; linarith
  have hL0 : 0 < Real.log n := by linarith
  have hLL0 : 0 < Real.log (Real.log n) := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  linarith [hb.1, hb.2.1]

/-- **Asymptotic formula for the number of remainders.** Let $s(n)$ be the number of distinct
remainders $n \bmod k$ with $1 \le k \le \lfloor n/2 \rfloor$ and let $c$ be the remainder-set
constant. Then, as $n \to \infty$ over the natural numbers,
$s(n) - cn = O\bigl(n / (\log n \cdot \log \log n)\bigr)$, and $s(n)/n \to c$.

Source: Omkar Baraskar and Ingrid Vukusic, *Bounds for Sets of Remainders*, Journal of
Integer Sequences 29 (2026), Article 26.1.4, Theorem 1 (`thm:asymp`). -/
public theorem remainderCount_asymptotic :
    (fun n : ℕ => (remainderCount n : ℝ) - remainderConstant * n) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) / (Real.log n * Real.log (Real.log n))) ∧
      Filter.Tendsto (fun n : ℕ => (remainderCount n : ℝ) / n) Filter.atTop
        (nhds remainderConstant)
    := by
  exact ⟨remainder_error_isBigO, ratio_limit_of_error
    (fun n => (remainderCount n : ℝ)) remainderConstant remainder_error_isBigO⟩

end

end MetaMathlibExt
