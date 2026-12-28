/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.AlmostPrimeIndex
public import MathlibExt.NumberTheory.PrimeCounting.LandauAlmostPrimeAsymptotic
public import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeUniformUpperBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.BorelCaratheodory
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import MathlibExt.Analysis.LaplaceTransform.NewmanTauberian
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import MathlibExt.NumberTheory.PrimeCounting.NormalizedThetaError
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog

/-!
# Primes of semiprime index and semiprimes of prime index

`MetaMathlibExt.primes_of_semiprime_index_count_sub_semiprimes_of_prime_index` shows that
primes of semiprime index eventually outnumber semiprimes of prime index. The difference has
leading term `x * log (log x) * log (log (log x)) / (log x)^3` and an error of order
`O(x * log (log x) / (log x)^3)`.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Corollary 1.
-/

namespace MetaMathlibExt

open Filter Asymptotics Topology Real

private noncomputable abbrev countAt (j k : ℕ) (x : ℝ) : ℕ :=
  Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet j [k] ∧ (n : ℝ) ≤ x}

private noncomputable abbrev scale (x : ℝ) : ℝ := x * log (log x) / log x ^ 3

private lemma eventually_lt_of_remainder (f g : ℝ → ℕ)
    (h : (fun x => (f x : ℝ) - g x - scale x * log (log (log x))) =O[atTop] scale) :
    ∀ᶠ x : ℝ in atTop, g x < f x := by
  obtain ⟨C, _, hC⟩ := h.exists_pos
  filter_upwards [hC.bound, eventually_gt_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).eventually_gt_atTop C]
    with x hbound hx h₂ h₃
  change 0 < log (log x) at h₂
  change C < log (log (log x)) at h₃
  have hs : 0 < scale x := div_pos (mul_pos (by linarith) h₂) (pow_pos (log_pos hx) _)
  rw [norm_eq_abs, norm_of_nonneg hs.le] at hbound
  have hl := (abs_le.mp hbound).1
  have hp : (g x : ℝ) < f x := by nlinarith [mul_lt_mul_of_pos_left h₃ hs]
  exact_mod_cast hp

private noncomputable abbrev tally (k : ℕ) (x : ℝ) : ℝ := almostPrimeCounting k ⌊x⌋₊

private lemma tally_pair {j k : ℕ} (hinf : (Set.ofPred (Nat.IsAlmostPrime j)).Infinite)
    {x : ℝ} (hx : 0 ≤ x) : (countAt j k x : ℝ) = tally k (tally j x) := by
  classical
  simp only [tally, Nat.floor_natCast, Nat.cast_inj]
  let t := (Finset.Ioc 0 (almostPrimeCounting j ⌊x⌋₊)).filter (Nat.IsAlmostPrime k)
  suffices ht : (t : Set ℕ).ncard = countAt j k x by
    rw [Set.ncard_coe_finset] at ht
    simpa only [t, almostPrimeCounting_eq_card_filter] using ht.symm
  refine Set.ncard_congr (fun i _ ↦ Nat.nth (Nat.IsAlmostPrime j) (i - 1)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨⟨hip, him⟩, hik⟩ := Finset.mem_filter.mp hi
      |>.imp_left Finset.mem_Ioc.mp
    refine ⟨⟨i, hik, hip, rfl⟩, ?_⟩
    rw [← Nat.le_floor_iff hx, ← Nat.lt_succ_iff, ← Nat.lt_nth_iff_count_lt hinf]
    rw [Nat.succ_eq_add_one]
    rw [almostPrimeCounting_eq_count] at him
    omega
  · intro a b ha hb he
    have he' := (Nat.nth_strictMono hinf).injective he
    have ha' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
    have hb' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
    omega
  · rintro n ⟨⟨i, hik, hip, rfl⟩, hn⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hip, ?_⟩, hik⟩, rfl⟩
    rw [← Nat.le_floor_iff hx, ← Nat.lt_succ_iff, ← Nat.lt_nth_iff_count_lt hinf] at hn
    rw [Nat.succ_eq_add_one] at hn
    rw [almostPrimeCounting_eq_count]
    omega

private lemma infinite_primes_one : (Set.ofPred (Nat.IsAlmostPrime 1)).Infinite := by
  convert Nat.infinite_setOfPred_prime using 1
  ext n
  exact Nat.isAlmostPrime_one_iff

private lemma infinite_primes_two : (Set.ofPred (Nat.IsAlmostPrime 2)).Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun n ↦ ?_
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨2 * p, Nat.prime_two.mul_isAlmostPrime_two hp', by omega⟩

private lemma log_of_comparable {s t : ℝ} (hs : 0 < s) (h : s / 2 ≤ t ∧ t ≤ 2 * s) :
    |log t - log s| ≤ 1 := by
  have ht : 0 < t := by linarith [h.1]
  rw [← log_div ht.ne' hs.ne', abs_le, ← neg_le_neg_iff (a := log (t / s)),
    ← log_inv]
  constructor
  · rw [inv_div]
    refine (log_le_sub_one_of_pos (div_pos hs ht)).trans ?_
    linarith [(div_le_iff₀ ht).2 (by linarith [h.1] : s ≤ 2 * t)]
  · refine (log_le_sub_one_of_pos (div_pos ht hs)).trans ?_
    linarith [(div_le_iff₀ hs).2 (by linarith [h.2] : t ≤ 2 * s)]

/-- Estimate the difference of the two compositions after normalizing both counts by log x / x. -/
private lemma composition_error {L l m M N u v w z C : ℝ}
    (hc : 1 ≤ C) (hl : 2 * C + 8 ≤ l) (hL : l ^ 2 ≤ L)
    (hm : 0 ≤ m ∧ m ≤ l) (hM : |M - L| ≤ 2 * l) (hN : |N - L| ≤ 2 * l)
    (hD : |N - M - m| ≤ 2) (hu : |u - 1| ≤ C / L) (hv : |v - l| ≤ C)
    (hw : |w - v| ≤ C * l / L) (hz : |z - 1| ≤ 2 * C / L) :
    |(u * w * (L / M) - v * z * (L / N)) * (L / l) - m| ≤ 20 * C + 60 := by
  have hl₀ : 0 < l := by linarith
  have hL₀ : 0 < L := (sq_pos_of_pos hl₀).trans_le hL
  have hlarge : 4 * l ≤ L := by nlinarith [mul_nonneg hl₀.le (show 0 ≤ l - 4 by linarith)]
  have inv_bound (t : ℝ) (ht : |t - L| ≤ 2 * l) :
      0 < t ∧ |L / t| ≤ 2 ∧ |L / t - 1| ≤ 4 * l / L := by
    have ht' := (abs_le.mp ht).1
    have ht₀ : 0 < t := by linarith
    refine ⟨ht₀, ?_, ?_⟩
    · rw [abs_of_pos (div_pos hL₀ ht₀), div_le_iff₀ ht₀]
      linarith
    · rw [div_sub_one ht₀.ne', abs_div, abs_of_pos ht₀, abs_sub_comm, div_le_div_iff₀ ht₀ hL₀]
      calc
        _ ≤ (2 * l) * L := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hl₀.le (show 0 ≤ 2 * t - L by linarith)]
  obtain ⟨hM₀, hMi, hMe⟩ := inv_bound M hM
  obtain ⟨hN₀, hNi, hNe⟩ := inv_bound N hN
  have huu : |u| ≤ 2 := by
    have hh : C / L ≤ 1 := (div_le_one₀ hL₀).2 (by linarith)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  have hvv : |v| ≤ 2 * l := abs_le.mpr
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  have hprod : |u * w - v| ≤ 4 * C * l / L := by
    rw [show u * w - v = u * (w - v) + (u - 1) * v by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 2 * (C * l / L) + (C / L) * (2 * l) := by gcongr
      _ = _ := by ring
  have hfirst : |((u * w - v) * (L / M) - v * (z - 1) * (L / N)) * (L / l)| ≤ 16 * C := by
    rw [abs_mul, abs_of_pos (div_pos hL₀ hl₀)]
    calc
      _ ≤ (|(u * w - v) * (L / M)| + |v * (z - 1) * (L / N)|) * (L / l) := by
        gcongr; exact abs_sub _ _
      _ ≤ ((4 * C * l / L) * 2 + (2 * l) * (2 * C / L) * 2) * (L / l) := by
        simp only [abs_mul]; gcongr
      _ = _ := by field_simp; ring
  have hfac : |L / M * (L / N) - 1| ≤ 12 * l / L := by
    rw [show L / M * (L / N) - 1 = L / M * (L / N - 1) + (L / M - 1) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 2 * (4 * l / L) + 4 * l / L := by gcongr
      _ = _ := by ring
  have hvl : |v / l| ≤ 2 := by
    rwa [abs_div, abs_of_pos hl₀, div_le_iff₀ hl₀]
  have hd : |N - M| ≤ 2 * l := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hD
    exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hsecond : |v / l * (L / M * (L / N) - 1) * (N - M)| ≤ 48 := by
    simp only [abs_mul]
    calc
      _ ≤ 2 * (12 * l / L) * (2 * l) := by gcongr
      _ = 48 * (l ^ 2 / L) := by ring
      _ ≤ 48 := by linarith [(div_le_one₀ hL₀).mpr hL]
  have hthird : |v / l * (N - M - m)| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hvl hD (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hfourth : |(v / l - 1) * m| ≤ C := by
    rw [abs_mul, div_sub_one hl₀.ne', abs_div, abs_of_pos hl₀, abs_of_nonneg hm.1]
    exact (mul_le_mul (div_le_div_of_nonneg_right hv hl₀.le) hm.2 hm.1
      (div_nonneg (by linarith) hl₀.le)).trans_eq (div_mul_cancel₀ C hl₀.ne')
  rw [show (u * w * (L / M) - v * z * (L / N)) * (L / l) - m =
    ((u * w - v) * (L / M) - v * (z - 1) * (L / N)) * (L / l) +
    v / l * (L / M * (L / N) - 1) * (N - M) +
    v / l * (N - M - m) + (v / l - 1) * m by field_simp; ring]
  grw [abs_add_le, abs_add_le, abs_add_le, hfirst, hsecond, hthird, hfourth]
  linarith

private noncomputable abbrev density (k : ℕ) (x : ℝ) : ℝ := tally k x * log x / x

private lemma tally_atTop {k : ℕ} (h : (Set.ofPred (Nat.IsAlmostPrime k)).Infinite) :
    Tendsto (tally k) atTop atTop := by
  classical
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun b ↦ ?_)
  filter_upwards [tendsto_nat_floor_atTop.eventually_ge_atTop (Nat.nth (Nat.IsAlmostPrime k) b)]
    with x hx
  rw [almostPrimeCounting_eq_count, ← Nat.count_nth_of_infinite h b]
  exact Nat.count_monotone _ (by omega)

private lemma density_two_coarse : ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ x : ℝ in atTop, |density 2 x - log (log x)| ≤ C := by
  classical
  obtain ⟨C, hC, h⟩ := (almostPrimeIndexSet_count_asymptotic (k := 2) (ks := [])
    (by simp)).exists_pos
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [h.bound, eventually_gt_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with x hh hx hl
  change 0 < log (log x) at hl
  have hx' : 0 < x := by linarith
  have hL := log_pos hx
  have he : {n : ℕ | n ∈ almostPrimeIndexSet 2 [] ∧ (n : ℝ) ≤ x} =
      (((Finset.Ioc 0 ⌊x⌋₊).filter (Nat.IsAlmostPrime 2) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, almostPrimeIndexSet_nil, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ioc, Nat.le_floor_iff hx'.le]
    exact ⟨fun ⟨hn, hnx⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hn.1, hnx⟩, hn⟩,
      fun ⟨⟨_, hnx⟩, hn⟩ ↦ ⟨hn, hnx⟩⟩
  rw [he, Set.ncard_coe_finset, ← almostPrimeCounting_eq_card_filter] at hh
  change ‖tally 2 x - _‖ ≤ C * ‖_‖ at hh
  norm_num [mul_div_cancel_right₀ _ hl.ne'] at hh
  rw [show density 2 x - log (log x) =
      (tally 2 x - x / log x * log (log x)) * (log x / x) by unfold density; field_simp,
    abs_mul, abs_of_pos (div_pos hL hx')]
  calc
    _ ≤ (C * (x / log x)) * (log x / x) := by
      gcongr
      simpa [norm_eq_abs, abs_of_pos hx', abs_of_pos hL] using hh
    _ ≤ C + 1 := by field_simp; linarith

private noncomputable abbrev primesUpTo (x : ℝ) := Nat.primesLE ⌊x⌋₊

private lemma mem_primesUpTo {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primesUpTo x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  rw [Nat.mem_primesLE, Nat.le_floor_iff hx]

private lemma card_primesUpTo (x : ℝ) : ((primesUpTo x).card : ℝ) = tally 1 x := by
  rw [Nat.primesLE_card_eq_primeCounting, tally, almostPrimeCounting_eq_count]
  congr 1
  change Nat.count Nat.Prime _ = _
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp [Nat.isAlmostPrime_one_iff]

private lemma semiprime_factors {n : ℕ} (h : Nat.IsAlmostPrime 2 n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q = n := by
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp h.2
  have hpq := n.isChain_primeFactorsList
  rw [hlist] at hpq
  exact ⟨p, q, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]),
    Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]), by simpa using hpq,
    by simpa [hlist] using Nat.prod_primeFactorsList h.1⟩

private lemma hyperbola_count {x : ℝ} (hx : 0 ≤ x) :
    tally 2 x = ∑ p ∈ primesUpTo (√x),
      (((primesUpTo (x / p)).filter (p ≤ ·)).card : ℝ) := by
  classical
  let Q (p : ℕ) := (primesUpTo (x / p)).filter (p ≤ ·)
  let T := (primesUpTo (√x)).sigma Q
  have hmem (p q : ℕ) : Sigma.mk p q ∈ T ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ (p : ℝ) * q ≤ x := by
    simp only [T, Q, Finset.mem_sigma, mem_primesUpTo (sqrt_nonneg _), Finset.mem_filter,
      mem_primesUpTo (div_nonneg hx (Nat.cast_nonneg p))]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨hq, hq'⟩, hpq⟩
      exact ⟨hp, hq', hpq, by simpa [mul_comm] using
        (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mp hq⟩
    · rintro ⟨hp, hq, hpq, hprod⟩
      have hpp : (p : ℝ) ^ 2 ≤ x :=
        (by rw [sq]; gcongr : (p : ℝ) ^ 2 ≤ (p : ℝ) * q).trans hprod
      exact ⟨⟨(le_sqrt (Nat.cast_nonneg _) hx).mpr (by simpa [sq] using hpp), hp⟩,
        ⟨(le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr (by simpa [mul_comm] using hprod), hq⟩,
        hpq⟩
  have eqn : T.card = almostPrimeCounting 2 ⌊x⌋₊ := by
    rw [almostPrimeCounting_eq_card_filter]
    apply Finset.card_bij (fun a _ ↦ a.1 * a.2)
    · rintro ⟨p, q⟩ h
      obtain ⟨hp, hq, _, hle⟩ := (hmem p q).mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hq.pos,
        (Nat.le_floor_iff hx).mpr (by simpa using hle)⟩, hp.mul_isAlmostPrime_two hq⟩
    · rintro ⟨p, q⟩ h₁ ⟨r, s⟩ h₂ (he : p * q = r * s)
      obtain ⟨hp, hq, hpq, _⟩ := (hmem p q).mp h₁
      obtain ⟨hr, hs, hrs, _⟩ := (hmem r s).mp h₂
      have hpr : p ≤ r := by
        have hd : r ∣ p * q := he ▸ dvd_mul_right r s
        rcases hr.dvd_mul.mp hd with hd | hd
        · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).ge
        · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm ▸ hpq
      have hrp : r ≤ p := by
        have hd : p ∣ r * s := he ▸ dvd_mul_right p q
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd).ge
        · exact ((Nat.prime_dvd_prime_iff_eq hp hs).mp hd).symm ▸ hrs
      obtain rfl := le_antisymm hpr hrp
      obtain rfl := Nat.mul_left_cancel hp.pos he
      rfl
    · intro n hn
      obtain ⟨hi, hn'⟩ := Finset.mem_filter.mp hn
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := semiprime_factors hn'
      exact ⟨⟨p, q⟩, (hmem p q).mpr ⟨hp, hq, hpq, by
        simpa using (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hi).2⟩, rfl⟩
  rw [tally, ← eqn, Finset.card_sigma, Nat.cast_sum]

private lemma hyperbola_error {x : ℝ} (hx : 0 ≤ x) :
    |tally 2 x - ∑ p ∈ primesUpTo (√x), tally 1 (x / p)| ≤ tally 1 (√x) ^ 2 := by
  classical
  rw [hyperbola_count hx, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _p ∈ primesUpTo (√x), tally 1 (√x) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp' := ((mem_primesUpTo (sqrt_nonneg x)).mp hp).1
      let Q := primesUpTo (x / p)
      have hcard := Finset.card_filter_add_card_filter_not (s := Q) (p ≤ ·)
      have hsub : (Q.filter fun q ↦ ¬p ≤ q) ⊆ primesUpTo (√x) := by
        intro q hq
        obtain ⟨hq, hl⟩ := Finset.mem_filter.mp hq
        exact (mem_primesUpTo (sqrt_nonneg x)).mpr ⟨(Nat.cast_le.mpr (le_of_lt
          (lt_of_not_ge hl))).trans hp', Nat.prime_of_mem_primesLE hq⟩
      rw [← card_primesUpTo, ← card_primesUpTo]
      change |(((Q.filter (p ≤ ·)).card : ℕ) : ℝ) - Q.card| ≤ _
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (Finset.card_filter_le ..)))]
      have h₁ : ((Q.filter (p ≤ ·)).card : ℝ) + (Q.filter fun q ↦ ¬p ≤ q).card = Q.card := by
        exact_mod_cast hcard
      linarith [Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_primesUpTo, sq]

private noncomputable abbrev weight (x : ℝ) (p : ℕ) :=
  (1 / (p : ℝ)) * (log x / log (x / p))

private noncomputable abbrev weightedSum (x : ℝ) := ∑ p ∈ primesUpTo (√x), weight x p

private lemma recip_bound : ∀ᶠ x : ℝ in atTop,
    ∑ p ∈ primesUpTo (√x), 1 / (p : ℝ) ≤ 2 * log (log x) := by
  have h := tendsto_sum_primesLE_one_div_sub_log_log.eventually
    (gt_mem_nhds (lt_add_one meisselMertensConstant))
  filter_upwards [(tendsto_nat_floor_atTop.comp tendsto_sqrt_atTop).eventually h,
    (tendsto_nat_floor_atTop.comp tendsto_sqrt_atTop).eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (meisselMertensConstant + 1),
    eventually_ge_atTop (1 : ℝ)] with x hx hy hB hx₀
  change 2 ≤ ⌊√x⌋₊ at hy
  change meisselMertensConstant + 1 ≤ log (log x) at hB
  have hn : (1 : ℝ) < ⌊√x⌋₊ := by exact_mod_cast (by omega : 1 < ⌊√x⌋₊)
  have hs : (⌊√x⌋₊ : ℝ) ≤ x := (Nat.floor_le (sqrt_nonneg _)).trans
    (sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hx₀ (by decide : 2 ≠ 0)⟩)
  have hlog := log_le_log (log_pos hn) (log_le_log (by linarith) hs)
  change (∑ p ∈ primesUpTo (√x), 1 / (p : ℝ)) - log (log ⌊√x⌋₊) < _ at hx
  linarith

private lemma quotient_bounds {p : ℕ} {x : ℝ} (hx : 1 < x) (hp : p ∈ primesUpTo (√x)) :
    √x ≤ x / p ∧ log x / 2 ≤ log (x / p) ∧ 0 ≤ weight x p ∧ weight x p ≤ 2 / p := by
  obtain ⟨hpx, hpp⟩ := (mem_primesUpTo (sqrt_nonneg _)).mp hp
  have hx₀ : 0 < x := by linarith
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
  have hq : √x ≤ x / p := by
    rw [le_div_iff₀ hp₀]
    exact (mul_le_mul_of_nonneg_left hpx (sqrt_nonneg _)).trans_eq (mul_self_sqrt hx₀.le)
  have hl := log_le_log (sqrt_pos.mpr hx₀) hq
  rw [log_sqrt hx₀.le] at hl
  have ht : 0 < log (x / p) := by linarith [log_pos hx]
  refine ⟨hq, hl, by
    unfold weight; exact mul_nonneg (by positivity) (div_nonneg (log_pos hx).le ht.le), ?_⟩
  calc
    weight x p ≤ (1 / p) * 2 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ ht).2 (by linarith)) (by positivity)
    _ = _ := by ring

private lemma weighted_approx {A : ℝ} (ha : 1 ≤ A)
    (h : ∀ᶠ x : ℝ in atTop, |density 1 x - 1| ≤ A / log x) :
    ∀ᶠ x : ℝ in atTop, |density 2 x - weightedSum x| ≤
      (16 + 8 * A) * log (log x) / log x := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  filter_upwards [tendsto_sqrt_atTop.eventually_ge_atTop X, recip_bound,
    tendsto_log_atTop.eventually_ge_atTop (2 * A),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hx hrec hL hl hx₁
  change X ≤ √x at hx
  change 1 ≤ log (log x) at hl
  have hx₀ : 0 < x := by linarith
  have hL₀ := log_pos hx₁
  have hs := sqrt_pos.mpr hx₀
  have hLs : 0 < log (√x) := by rw [log_sqrt hx₀.le]; positivity
  have hroot : tally 1 (√x) ≤ 4 * √x / log x := by
    have hroot' := hX (√x) hx
    have he : A / log (√x) ≤ 1 := by
      rw [div_le_one₀ hLs, log_sqrt hx₀.le]; linarith
    have hu := (abs_le.mp (hroot'.trans he)).2
    unfold density at hu
    rw [log_sqrt hx₀.le] at hu
    rw [le_div_iff₀ hL₀]
    linarith [(div_le_iff₀ hs).mp (by linarith : tally 1 (√x) * (log x / 2) / √x ≤ 2)]
  let F := ∑ p ∈ primesUpTo (√x), tally 1 (x / p)
  have hdiag : |density 2 x - F * (log x / x)| ≤ 16 / log x := by
    rw [show density 2 x - F * (log x / x) = (tally 2 x - F) * (log x / x) by
      unfold density; ring, abs_mul, abs_of_pos (div_pos hL₀ hx₀)]
    calc
      _ ≤ (4 * √x / log x) ^ 2 * (log x / x) := by
        gcongr
        exact (hyperbola_error hx₀.le).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hroot 2)
      _ = _ := by field_simp; nlinarith [sq_sqrt hx₀.le]
  have hsum : |F * (log x / x) - weightedSum x| ≤ 8 * A * log (log x) / log x := by
    dsimp only [F, weightedSum]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ p ∈ primesUpTo (√x), (4 * A / log x) * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hq, hlog, hw₀, hw₁⟩ := quotient_bounds hx₁ hp
        have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
        have hq₀ := hs.trans_le hq
        have hlog₀ : 0 < log (x / p) := by linarith
        rw [show tally 1 (x / p) * (log x / x) - weight x p =
            (density 1 (x / p) - 1) * weight x p by
          unfold density weight; field_simp, abs_mul, abs_of_nonneg hw₀]
        have ht : A / log (x / p) ≤ 2 * A / log x := by
          rw [div_le_div_iff₀ hlog₀ hL₀]
          nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * A)]
        exact (mul_le_mul ((hX _ (hx.trans hq)).trans ht) hw₁ hw₀ (by positivity)).trans_eq
          (by ring)
      _ = (4 * A / log x) * ∑ p ∈ primesUpTo (√x), (1 / (p : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hrec (by positivity : 0 ≤ 4 * A / log x)).trans_eq
        (by ring)
  refine (abs_sub_le _ (F * (log x / x)) _).trans ((add_le_add hdiag hsum).trans ?_)
  rw [add_mul, add_div]
  gcongr
  linarith

private lemma dyadic_log_sum (a m : ℕ) :
    ∑ p ∈ (2 ^ m * a).primesLE \ a.primesLE, log p / p ≤ (2 * log 4) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : a.primesLE ⊆ (2 ^ m * a).primesLE := Nat.primesLE_mono
      (Nat.le_mul_of_pos_left a (by positivity))
    have hsub' : (2 ^ m * a).primesLE ⊆ (2 * (2 ^ m * a)).primesLE :=
      Nat.primesLE_mono (by omega)
    rw [pow_succ', mul_assoc, Finset.sum_sdiff_eq_sub (hsub.trans hsub')]
    have hs := Nat.sum_primesLE_sdiff_log_div_le (2 ^ m * a)
    rw [Finset.sum_sdiff_eq_sub hsub'] at hs
    rw [Finset.sum_sdiff_eq_sub hsub] at ih
    push_cast
    linarith

private lemma log_sum_interval {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesUpTo v \ primesUpTo u, log p / p ≤
      (2 * log 4) * ((log v - log u + 1) / log 2 + 1) := by
  let a := ⌊u⌋₊
  have ha : (1 : ℝ) ≤ a := by
    exact_mod_cast (Nat.one_le_floor_iff u).mpr (by linarith)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hau : (a : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hdiff := Nat.lt_floor_add_one u
  change u < (a : ℝ) + 1 at hdiff
  have hratio : 1 ≤ v / a := (one_le_div ha₀).mpr (hau.trans huv)
  have htwo : 0 < log 2 := log_pos (by norm_num)
  let m := ⌈log (v / a) / log 2⌉₊
  have hm : log (v / a) ≤ m * log 2 :=
    (div_le_iff₀ htwo).mp (Nat.le_ceil _)
  have hp : v ≤ (2 ^ m * a : ℝ) := by
    rw [← div_le_iff₀ ha₀, ← log_le_log_iff (by positivity) (by positivity), log_pow]
    exact hm
  have hset : primesUpTo v ⊆ (2 ^ m * a).primesLE := by
    apply Nat.primesLE_mono
    apply Nat.cast_le (α := ℝ).mp
    push_cast
    exact (Nat.floor_le (by linarith)).trans hp
  have hm' : (m : ℝ) ≤ (log v - log u + 1) / log 2 + 1 := by
    apply (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hratio) htwo.le)).le.trans
    gcongr
    rw [log_div (by linarith) ha₀.ne']
    have hh := log_of_comparable (s := u) (t := a) (by linarith) ⟨by linarith, by linarith⟩
    linarith [(abs_le.mp hh).1]
  calc
    _ ≤ ∑ p ∈ (2 ^ m * a).primesLE \ a.primesLE, log p / p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff_left _ hset)
      exact fun p _ _ ↦ div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := (dyadic_log_sum a m).trans (mul_le_mul_of_nonneg_left hm' (by positivity))

private lemma weight_variation {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x)
    (hM : log x / 2 ≤ log y) (hl : log x - log y ≤ 2 * log (log x))
    {p : ℕ} (hp : p ∈ primesUpTo (√y)) :
    |weight y p - weight x p| ≤ (16 * log (log x) / log x ^ 2) * (log p / p) := by
  have hx := hy.trans_le hyx
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  have hxL := log_pos hx
  have hyL := log_pos hy
  have hy₀ : 0 < y := by linarith
  have hx₀ : 0 < x := by linarith
  have hxy := log_le_log hy₀ hyx
  have hsub := Nat.primesLE_mono (Nat.floor_mono (sqrt_le_sqrt hyx))
  have hd₁ := (quotient_bounds hy hp).2.1
  have hd₂ := (quotient_bounds hx (hsub hp)).2.1
  have h₁ : 0 < log (y / p) := by linarith
  have h₂ : 0 < log (x / p) := by linarith
  have he : weight y p - weight x p =
      (log x - log y) / (log (y / p) * log (x / p)) * (log p / p) := by
    unfold weight
    rw [log_div hy₀.ne' hp₀.ne', log_div hx₀.ne' hp₀.ne'] at *
    field_simp
    ring
  rw [he, abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hxy) (by positivity))
    (div_nonneg (log_natCast_nonneg _) hp₀.le))]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (log_natCast_nonneg _) hp₀.le)
  have hll : 0 ≤ log (log x) := by linarith
  have hd : log x ^ 2 ≤ 8 * (log (y / p) * log (x / p)) := by
    nlinarith [mul_le_mul (show log x / 4 ≤ log (y / p) by linarith) hd₂
      (by positivity : 0 ≤ log x / 2) h₁.le]
  rw [div_le_div_iff₀ (mul_pos h₁ h₂) (sq_pos_of_pos hxL)]
  calc
    _ ≤ (2 * log (log x)) * (8 * (log (y / p) * log (x / p))) := by gcongr
    _ = _ := by ring

private lemma weighted_variation {x y : ℝ} (hy : 2 ≤ √y) (hy' : 1 < y) (hyx : y ≤ x)
    (hM : log x / 2 ≤ log y) (hl : log x - log y ≤ 2 * log (log x))
    (hl' : 1 ≤ log (log x)) :
    |weightedSum y - weightedSum x| ≤
      (128 + 16 * log 4 * (2 / log 2 + 1)) * log (log x) / log x := by
  let A := primesUpTo (√x)
  let B := primesUpTo (√y)
  have hsub : B ⊆ A := Nat.primesLE_mono (Nat.floor_mono (sqrt_le_sqrt hyx))
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  have hL := log_pos (hy'.trans_le hyx)
  have hll : 0 ≤ log (log x) := by linarith
  have hmain : |∑ p ∈ B, (weight y p - weight x p)| ≤ 128 * log (log x) / log x := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ p ∈ B, (16 * log (log x) / log x ^ 2) * (log p / p) :=
        Finset.sum_le_sum fun _ hp ↦ weight_variation hy' hyx hM hl hp
      _ = (16 * log (log x) / log x ^ 2) * ∑ p ∈ B, log p / p := (Finset.mul_sum ..).symm
      _ ≤ (16 * log (log x) / log x ^ 2) * (8 * log x) := by
        gcongr
        apply (Nat.sum_primesLE_log_div_le _).trans
        have hn : 0 < ⌊√y⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
        have hn' := Nat.floor_le (sqrt_nonneg y)
        gcongr
        exact hn'.trans ((sqrt_le_iff.mpr
          ⟨hy₀.le, le_self_pow₀ hy'.le (by decide : 2 ≠ 0)⟩).trans hyx)
      _ = _ := by field_simp; norm_num
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have htail : |∑ p ∈ A \ B, weight x p| ≤
      (16 * log 4 * (2 / log 2 + 1)) * log (log x) / log x := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ p ∈ A \ B, (8 / log x) * (log p / p) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hpA, hpB⟩ := Finset.mem_sdiff.mp hp
        have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hpA).pos
        have hp' : √y < (p : ℝ) := lt_of_not_ge fun h ↦ hpB
          ((mem_primesUpTo (sqrt_nonneg y)).mpr ⟨h, Nat.prime_of_mem_primesLE hpA⟩)
        have hlog := log_le_log (sqrt_pos.mpr hy₀) hp'.le
        rw [log_sqrt hy₀.le] at hlog
        obtain ⟨_, _, hw, hw'⟩ := quotient_bounds (hy'.trans_le hyx) hpA
        rw [abs_of_nonneg hw]
        apply hw'.trans
        rw [div_mul_div_comm, div_le_div_iff₀ hp₀ (mul_pos hL hp₀)]
        nlinarith [mul_nonneg hp₀.le (show 0 ≤ 8 * log p - 2 * log x by linarith)]
      _ = (8 / log x) * ∑ p ∈ A \ B, log p / p := (Finset.mul_sum ..).symm
      _ ≤ (8 / log x) * ((2 * log 4) * ((2 / log 2 + 1) * log (log x))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (log_sum_interval hy (sqrt_le_sqrt hyx)).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [log_sqrt hx₀.le, log_sqrt hy₀.le, add_mul, one_mul]
        apply add_le_add _ hl'
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right htwo]
        linarith
      _ = _ := by ring
  have he : weightedSum y - weightedSum x =
      (∑ p ∈ B, (weight y p - weight x p)) - ∑ p ∈ A \ B, weight x p := by
    rw [Finset.sum_sub_distrib, Finset.sum_sdiff_eq_sub hsub]
    unfold weightedSum
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add hmain htail).trans_eq (by ring))

private lemma normalized_logs {x u v C : ℝ} (hx : 1 < x) (hc : 1 ≤ C)
    (hl : 2 * C + 8 ≤ log (log x))
    (hu : |u - 1| ≤ C / log x) (hv : |v - log (log x)| ≤ C) :
    let P := x / log x * u
    let S := x / log x * v
    0 < P ∧ 0 < S ∧ |log P - log x| ≤ 2 * log (log x) ∧
      |log S - log x| ≤ 2 * log (log x) ∧ |log S - log P - log (log (log x))| ≤ 2 := by
  dsimp only
  have hx₀ : 0 < x := by linarith
  have hL₀ := log_pos hx
  have hl₀ : 1 ≤ log (log x) := by linarith
  have hl' : log (log x) ≤ log x := log_le_self hL₀.le
  have hu' : C / log x ≤ 1 / 2 := by rw [div_le_div_iff₀ hL₀ (by norm_num)]; linarith
  obtain ⟨hul, huu⟩ := abs_le.mp (hu.trans hu')
  obtain ⟨hvl, hvu⟩ := abs_le.mp hv
  have hu₀ : 0 < u := by linarith
  have hv₀ : 0 < v := by linarith
  have huLog : |log u| ≤ 1 := by
    simpa using log_of_comparable (s := 1) zero_lt_one (t := u) ⟨by linarith, by linarith⟩
  have hvLog := log_of_comparable (s := log (log x)) (by linarith) (t := v)
    ⟨by linarith, by linarith⟩
  have hm₀ := log_nonneg hl₀
  have hm₁ := log_le_sub_one_of_pos (x := log (log x)) (by linarith)
  rw [log_mul (div_pos hx₀ hL₀).ne' hv₀.ne', log_mul (div_pos hx₀ hL₀).ne' hu₀.ne',
    log_div hx₀.ne' hL₀.ne']
  obtain ⟨ha, hb⟩ := abs_le.mp huLog
  obtain ⟨hd, he⟩ := abs_le.mp hvLog
  refine ⟨by positivity, by positivity, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private lemma density_shift {A : ℝ} (ha : 1 ≤ A)
    (hp : ∀ᶠ x : ℝ in atTop, |density 1 x - 1| ≤ A / log x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
      |density 2 (tally 1 x) - density 2 x| ≤ B * log (log x) / log x := by
  let E := 16 + 8 * A
  let K := 128 + 16 * log 4 * (2 / log 2 + 1)
  have hE : 0 ≤ E := by dsimp [E]; linarith
  have hK : 1 ≤ K := by
    dsimp [K]; linarith [show 0 ≤ 16 * log 4 * (2 / log 2 + 1) by positivity]
  refine ⟨3 * E + K, by linarith, ?_⟩
  have hlim := tally_atTop infinite_primes_one
  have happ := weighted_approx ha hp
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    tendsto_log_atTop
  filter_upwards [happ, hlim.eventually happ, hp,
    (tendsto_sqrt_atTop.comp hlim).eventually_ge_atTop 2, hlim.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2 * A + 8),
    hsmall.bound zero_lt_one, eventually_gt_atTop (1 : ℝ)] with x h₁ h₂ h₃ hy hy' hl hs hx
  let y := tally 1 x
  change 1 < y at hy'
  change 2 ≤ √y at hy
  change 2 * A + 8 ≤ log (log x) at hl
  have hL := log_pos hx
  have hx₀ : 0 < x := by linarith
  have hl₀ : 1 ≤ log (log x) := by linarith
  have hlL := log_le_self hL.le
  simp only [Function.comp_apply, rpow_ofNat, rpow_one, norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg hL.le, one_mul] at hs
  have hyx : y ≤ x := by
    have hh := (abs_le.mp h₃).2
    have hA : A / log x ≤ 1 := (div_le_one₀ hL).mpr (by linarith)
    change y * log x / x - 1 ≤ A / log x at hh
    have h := (div_le_iff₀ hx₀).mp (show y * log x / x ≤ 2 by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ y) (show 0 ≤ log x - 2 by linarith)]
  have hlogs := normalized_logs hx ha hl h₃
    (v := log (log x)) (by simp; linarith)
  have he : x / log x * density 1 x = y := by unfold density y; field_simp
  rw [he] at hlogs
  have hh := (abs_le.mp hlogs.2.2.1).1
  have hyL : log x / 2 ≤ log y := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ log (log x)) (show 0 ≤ log (log x) - 4 by linarith)]
  have h₄ := weighted_variation hy hy' hyx hyL (by linarith) hl₀
  have h₂' : |density 2 y - weightedSum y| ≤ 2 * E * log (log x) / log x := by
    apply h₂.trans
    have hlog := log_le_log (log_pos hy') (log_le_log (by linarith) hyx)
    calc
      _ ≤ E * log (log x) / log y := by gcongr
      _ ≤ 2 * E * log (log x) / log x := by
        rw [div_le_div_iff₀ (log_pos hy') hL]
        nlinarith [mul_le_mul_of_nonneg_left hyL
          (by positivity : 0 ≤ 2 * E * log (log x))]
  refine (abs_sub_le _ (weightedSum y) _).trans ?_
  calc
    _ ≤ 2 * E * log (log x) / log x +
        (|weightedSum y - weightedSum x| + |weightedSum x - density 2 x|) :=
      add_le_add h₂' (abs_sub_le ..)
    _ ≤ _ := by
      rw [abs_sub_comm (weightedSum x)]
      change |density 2 x - weightedSum x| ≤ E * log (log x) / log x at h₁
      change |weightedSum y - weightedSum x| ≤ K * log (log x) / log x at h₄
      grw [h₄, h₁]
      apply le_of_eq
      ring

namespace PrimeEstimate

open Metric Set Chebyshev Nat.Primes

private lemma log_derivative_bound {f : ℂ → ℂ} {c z : ℂ} {r U : ℝ}
    (hr : 0 < r) (hU : 0 < U) (hf : Differentiable ℂ f)
    (hn : ∀ w ∈ ball c r, f w ≠ 0)
    (hsize : ∀ w ∈ ball c r, ‖f w / f c‖ ≤ exp U) (hz : dist z c ≤ r / 4) :
    ‖deriv f z / f z‖ ≤ 8 * U / r := by
  let g (w : ℂ) := f (c + w) / f c
  have hc := hn c (mem_ball_self hr)
  have hmem (w : ℂ) (hw : w ∈ ball 0 r) : c + w ∈ ball c r := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hgd : Differentiable ℂ g := by unfold g; fun_prop
  obtain ⟨F, hd, hzero, hF⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    0 r g hgd.differentiableOn (fun w hw ↦ div_ne_zero (hn _ (hmem w hw)) hc) 0
    (by simp [g, hc]) (mem_ball_self hr)
  have hreal : MapsTo F (ball 0 r) {w : ℂ | w.re ≤ U} := by
    intro w hw
    change (F w).re ≤ U
    rw [← exp_le_exp, ← Complex.norm_exp, hF _ hw]
    exact hsize _ (hmem w hw)
  let w := z - c
  have hw : ‖w‖ ≤ r / 4 := by simpa only [dist_eq_norm, w] using hz
  have hin : w ∈ ball 0 r := by rw [mem_ball_zero_iff]; linarith
  have hclose : closedBall w (r / 4) ⊆ ball 0 r := by
    intro v hv
    change dist v w ≤ _ at hv
    rw [mem_ball_zero_iff]
    linarith [dist_triangle v w 0, dist_zero_right v, dist_zero_right w]
  have hlocal : ‖deriv F w‖ ≤ (2 * U) / (r / 4) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    · exact ⟨hd.mono (ball_subset_closedBall.trans hclose),
        hd.continuousOn.mono (by rw [closure_ball _ (by positivity)]; exact hclose)⟩
    intro v hv
    have hdv : dist v w = r / 4 := hv
    have hvnorm : ‖v‖ ≤ r / 2 := by
      linarith [dist_triangle v w 0, dist_zero_right v, dist_zero_right w]
    have hvr : v ∈ ball 0 r := by rw [mem_ball_zero_iff]; linarith
    refine (Complex.borelCaratheodory_zero hU hd hreal hr hvr hzero).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < r - ‖v‖)]
    nlinarith [mul_le_mul_of_nonneg_left hvnorm hU.le]
  have hcz : c + w = z := by dsimp [w]; abel
  have hdg : HasDerivAt g (deriv f z / f c) w := by
    have hh := (hf (c + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add c)
    simpa [g, hcz] using hh.div_const (f c)
  have hder := (hd.differentiableAt (isOpen_ball.mem_nhds hin)).hasDerivAt.cexp
  have heq := hder.congr_of_eventuallyEq (f₁ := g) (by
    filter_upwards [isOpen_ball.mem_nhds hin] with v hv using (hF v hv).symm)
  have he := heq.unique hdg
  rw [hF _ hin] at he
  change (f (c + w) / f c) * deriv F w = deriv f z / f c at he
  rw [hcz] at he
  have hnz := hn z (by rw [mem_ball]; linarith)
  have hout : deriv f z / f z = deriv F w := by
    field_simp at he ⊢
    linear_combination -he
  rw [hout]
  exact hlocal.trans_eq (by ring)

private noncomputable abbrev height (t : ℝ) := 4 + |t|

private lemma log_height (t : ℝ) : 1 ≤ log (height t) := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 4) (show 4 ≤ height t by
    unfold height; linarith [abs_nonneg t])
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

private lemma zeta_regular (w : ℂ) (hw : w ≠ 1) :
    riemannZeta₁ w = (w - 1) * riemannZeta w := by
  rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]

/-- Polynomial control of the variation of the regularized zeta function near the line. -/
private lemma zeta_ratio_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ c : ℂ, c.re = 1 → ∀ w : ℂ,
    dist w c ≤ 1 / 4 → ‖riemannZeta₁ w / riemannZeta₁ c‖ ≤ exp (B * log (height c.im)) := by
  obtain ⟨C, A, hC, hA, hinv⟩ := exists_norm_inv_riemannZeta_le_rpow 1
  let K := Icc (1 : ℝ) 1 ×ℂ Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (differentiable_riemannZeta₁.continuous.continuousOn.inv₀ fun s hs ↦
      riemannZeta₁_ne_zero_of_one_le_re hs.1.1)
  let E := 1 + C + |D|
  have hE : 1 ≤ E := by unfold E; linarith [abs_nonneg D]
  let B := 2 + A + 8 * E
  refine ⟨B, by unfold B; linarith, fun c hc w hw ↦ ?_⟩
  let H := height c.im
  have hH : 4 ≤ H := by unfold H height; linarith [abs_nonneg c.im]
  have hH₀ : 0 < H := by linarith
  have hinv' : ‖(riemannZeta₁ c)⁻¹‖ ≤ E * H ^ A := by
    by_cases ht : |c.im| ≤ 2
    · have hh := hD c (show c ∈ K from ⟨⟨hc.ge, hc.le⟩, abs_le.mp ht⟩)
      exact hh.trans ((by unfold E; linarith [le_abs_self D] : D ≤ E).trans
        (le_mul_of_one_le_right (by linarith) (one_le_rpow (by linarith) hA)))
    have hcn : c ≠ 1 := by rintro rfl; norm_num at ht
    have hc₁ : 1 ≤ ‖c - 1‖ := by
      have hh := Complex.abs_im_le_norm (c - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at hh
      linarith
    have hi := hinv c hc.ge hc.le (by linarith : 2 ≤ |c.im|)
    rw [zeta_regular c hcn, mul_inv_rev, norm_mul, norm_inv (c - 1)]
    calc
      _ ≤ (C * |c.im| ^ A) * 1 := mul_le_mul hi (inv_le_one_of_one_le₀ hc₁) (by positivity)
        (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        apply mul_le_mul _ (rpow_le_rpow (abs_nonneg _) (by unfold H height; linarith) hA)
          (by positivity) (by linarith)
        unfold E; linarith [abs_nonneg D]
  have hupper : ‖riemannZeta₁ w‖ ≤ 8 * H ^ 2 := by
    by_cases e : w = 1
    · rw [e, riemannZeta₁_one, norm_one]; nlinarith
    have hwr : 1 / 2 ≤ w.re := by
      have hdist : ‖w - c‖ ≤ 1 / 4 := by rwa [← dist_eq_norm]
      have ht := (abs_le.mp ((Complex.abs_re_le_norm (w - c)).trans hdist)).1
      rw [Complex.sub_re, hc] at ht
      linarith
    have hcNorm : ‖c - 1‖ ≤ |c.im| := by
      simpa [Complex.sub_re, Complex.sub_im, hc] using Complex.norm_le_abs_re_add_abs_im (c - 1)
    have hwNorm : ‖w - 1‖ ≤ H := by
      linarith [dist_triangle w c 1, show dist c 1 ≤ |c.im| by rwa [dist_eq_norm],
        show |c.im| + 4 = H by unfold H height; ring, dist_eq_norm w (1 : ℂ)]
    have hwN : ‖w‖ ≤ H + 1 := by
      calc
        ‖w‖ ≤ ‖w - 1‖ + 1 := by simpa using norm_add_le (w - 1) 1
        _ ≤ _ := by linarith
    have hne := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    have hfrac : ‖w‖ / w.re ≤ 2 * (H + 1) := by
      rw [div_le_iff₀ (by linarith : 0 < w.re)]
      nlinarith [mul_le_mul_of_nonneg_left hwr (by linarith : 0 ≤ 2 * (H + 1))]
    rw [zeta_regular w e, norm_mul]
    calc
      _ ≤ ‖w - 1‖ * (1 / ‖w - 1‖ + 1 + ‖w‖ / w.re) :=
        mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos (by linarith) e) hne.le
      _ = 1 + ‖w - 1‖ * (1 + ‖w‖ / w.re) := by field_simp; ring
      _ ≤ 1 + H * (1 + 2 * (H + 1)) := by gcongr
      _ ≤ _ := by nlinarith
  have hlog : 1 ≤ log H := log_height _
  have hconst : 8 * E ≤ exp (8 * E * log H) := by
    linarith [add_one_le_exp (8 * E * log H), mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 8 * E by linarith)]
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ (8 * H ^ 2) * (E * H ^ A) := by gcongr
    _ = (8 * E) * exp (2 * log H + A * log H) := by
      rw [exp_add, mul_comm A, ← rpow_def_of_pos hH₀, mul_comm (2 : ℝ),
        ← rpow_def_of_pos hH₀, rpow_two]; ring
    _ ≤ exp (8 * E * log H) * exp (2 * log H + A * log H) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; unfold B; ring

open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted in
private lemma extension_strip : ∃ a B : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 ≤ B ∧ ∀ z : ℂ,
    -(a / (4 * log (height z.im))) ≤ z.re → z.re ≤ 0 →
      AnalyticAt ℂ normalizedThetaErrorContinuation z ∧
        ‖normalizedThetaErrorContinuation z‖ ≤ B := by
  obtain ⟨c, hc, hzero⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  obtain ⟨b, hb, hsize⟩ := zeta_ratio_bound
  obtain ⟨D, hD⟩ := logDirichletCorrection_bounded (σ := 3 / 4) (by norm_num)
  let a := min (1 / 8) (c / 2)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1 / 8 := min_le_left ..
  have hac : a < c := (min_le_right ..).trans_lt (half_lt_self hc)
  let K := 32 * b / a
  refine ⟨a, 9 * K + 2 * (|D| + 1), ha, by linarith, by unfold K; positivity, ?_⟩
  intro z hleft hright
  let H := height z.im
  let r := a / log H
  let u : ℂ := 1 + (z.im : ℂ) * Complex.I
  have hur : u.re = 1 := by simp [u]
  have hui : u.im = z.im := by simp [u]
  have hlog : 1 ≤ log H := log_height _
  have hH : 4 ≤ H := by unfold H height; linarith [abs_nonneg z.im]
  have hlog₀ : 0 < log H := by linarith
  have hr : 0 < r := div_pos ha hlog₀
  have hr' : r ≤ 1 / 4 := by
    rw [show r = a / log H from rfl, div_le_iff₀ hlog₀]
    linarith
  have hzn : ∀ w ∈ ball u r, riemannZeta₁ w ≠ 0 := by
    intro w hw
    rcases eq_or_ne w 1 with rfl | hn
    · simp
    rw [zeta_regular w hn]
    refine mul_ne_zero (sub_ne_zero.mpr hn) (hzero w hn ?_)
    have hd : ‖w - u‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw
    have hre := (abs_le.mp (Complex.abs_re_le_norm (w - u))).1
    have him := abs_sub_abs_le_abs_sub w.im u.im
    have him' := Complex.abs_im_le_norm (w - u)
    rw [Complex.sub_im, hui] at him'
    rw [hui] at him
    rw [Complex.sub_re, hur] at hre
    have hh : 2 + |w.im| ≤ H := by unfold H height; linarith
    have hlogw : 0 < log (2 + |w.im|) := log_pos (by linarith [abs_nonneg w.im])
    have hrw : r ≤ c / log (2 + |w.im|) := div_le_div₀ hc.le hac.le hlogw
      (log_le_log (by linarith [abs_nonneg w.im]) hh)
    linarith
  have hdist : dist (z + 1) u ≤ r / 4 := by
    have heq : z + 1 - u = (z.re : ℂ) := by apply Complex.ext <;> simp [u]
    rw [dist_eq_norm, heq, Complex.norm_real, norm_eq_abs, abs_of_nonpos hright]
    change -z.re ≤ a / log H / 4
    change -(a / (4 * log H)) ≤ z.re at hleft
    linarith [show a / (4 * log H) = a / log H / 4 by ring]
  have hs := hzn (z + 1) (show dist (z + 1) u < r by linarith)
  have hre : 3 / 4 ≤ (z + 1).re := by
    have h := Complex.abs_re_le_norm (z + 1 - u)
    rw [Complex.sub_re, hur] at h
    rw [dist_eq_norm] at hdist
    linarith [(abs_le.mp h).1]
  have hden := hre.trans (Complex.re_le_norm _)
  have hden₀ : 0 < ‖z + 1‖ := by linarith
  have hder := log_derivative_bound hr (show 0 < b * log H by positivity)
    differentiable_riemannZeta₁ hzn (fun w hw ↦ by
      simpa [hui] using hsize u hur w ((show dist w u < r from hw).le.trans hr')) hdist
  have hH' : 0 < H := by linarith
  have hsqrt := log_le_self (sqrt_nonneg H)
  rw [log_sqrt hH'.le] at hsqrt
  have hsq : log H ^ 2 ≤ 4 * H := by
    nlinarith [sq_sqrt hH'.le, pow_le_pow_left₀ hlog₀.le (show log H ≤ 2 * √H by linarith) 2]
  have hdu : 8 * (b * log H) / r ≤ K * H := by
    dsimp only [r, K]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 8 * b)]
  have hheight : H ≤ 9 * ‖z + 1‖ := by
    have h := Complex.abs_im_le_norm (z + 1)
    simp only [Complex.add_im, Complex.one_im, add_zero] at h
    unfold H height; linarith
  have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w + 1) z := analyticAt_id.add analyticAt_const
  have hζ := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd
    isOpen_univ (z + 1) (mem_univ _)
  have hcorr := logDirichletCorrection_analyticOn (z + 1) (show 1 / 2 < (z + 1).re by linarith)
  unfold normalizedThetaErrorContinuation shiftedLogDirichletContinuation logDirichletContinuation
  have hcomp := ((hζ.deriv.div hζ hs).neg.sub hcorr).comp (f := fun w : ℂ ↦ w + 1) hshift
  refine ⟨(hcomp.sub analyticAt_const).div hshift (norm_pos_iff.mp hden₀), ?_⟩
  rw [norm_div, div_le_iff₀ hden₀]
  refine (norm_sub_le ..).trans ?_
  rw [norm_one]
  apply (add_le_add_left (norm_sub_le ..) _).trans
  rw [norm_neg]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hderiv := hder.trans (hdu.trans (mul_le_mul_of_nonneg_left hheight hK))
  have hcorrection := (hD (z + 1) hre).trans (le_abs_self D)
  have hscale : 1 ≤ 2 * ‖z + 1‖ := by linarith only [hden]
  calc
    _ ≤ K * (9 * ‖z + 1‖) + (|D| + 1) := by linarith only [hderiv, hcorrection]
    _ ≤ K * (9 * ‖z + 1‖) + (|D| + 1) * (2 * ‖z + 1‖) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hscale)
    _ = _ := by ring

open MeasureTheory

private noncomputable abbrev thetaError (t : ℝ) : ℂ := normalizedThetaError t

private noncomputable def delayed (d t : ℝ) : ℂ :=
  (Ioi d).indicator (fun u ↦ thetaError (u - d)) t

private noncomputable abbrev errorBound := log 4 + 1

private lemma errorBound_pos : 0 < errorBound := by
  unfold errorBound; positivity

private lemma measurable_error : Measurable thetaError :=
  Complex.measurable_ofReal.comp measurable_normalizedThetaError

private lemma measurable_delayed (d : ℝ) : Measurable (delayed d) :=
  (measurable_error.comp (measurable_id.sub_const d)).indicator measurableSet_Ioi

private lemma error_bound (t : ℝ) : ‖thetaError t‖ ≤ errorBound := by
  simpa [thetaError] using abs_normalizedThetaError_le t

private lemma delay_bound (d t : ℝ) : ‖delayed d t‖ ≤ errorBound := by
  by_cases h : d < t
  · simpa [delayed, h] using error_bound (t - d)
  · simpa [delayed, h] using errorBound_pos.le

private lemma delayed_transform {d : ℝ} (hd : 0 ≤ d) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (thetaError - delayed d) s
      ((1 - Complex.exp (-s * d)) * normalizedThetaErrorContinuation s) := by
  have h := hasLaplace_normalizedThetaError s hs
  have hd' := laplaceConvergent_of_norm_le_exp (delayed d) 0 errorBound
    (measurable_delayed d).aestronglyMeasurable errorBound_pos.le
    (fun t _ ↦ by simpa using delay_bound d t) hs
  have he : laplace (delayed d) s = Complex.exp (-s * d) * laplace thetaError s := by
    let g (u : ℝ) := (Ioi (0 : ℝ)).indicator (fun v ↦ Complex.exp (-s * v) * thetaError v) u
    have hfun : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-s * t) * delayed d t) =
        fun t ↦ Complex.exp (-s * d) * g (t - d) := by
      funext t
      rcases lt_or_ge d t with ht | ht
      · have ht₀ := hd.trans_lt ht
        simp only [delayed, g, indicator_of_mem (show t ∈ Ioi d from ht),
          indicator_of_mem (show t ∈ Ioi 0 from ht₀),
          indicator_of_mem (show t - d ∈ Ioi 0 from sub_pos.mpr ht), Complex.ofReal_sub]
        rw [← mul_assoc, ← Complex.exp_add, show -s * d + -s * (t - d) = -s * t by ring]
      · simp [delayed, g, ht.not_gt, show ¬ 0 < t - d by linarith]
    unfold laplace
    simp only [smul_eq_mul, ← integral_indicator measurableSet_Ioi, hfun]
    rw [integral_const_mul, integral_sub_right_eq_self]
  rw [sub_mul, one_mul, ← show laplace thetaError s = _ from h.2, ← he]
  exact hasLaplace_sub h.1 hd'

private lemma bounded_integrable {f : ℝ → ℂ} (hf : Measurable f)
    (h : ∀ t, ‖f t‖ ≤ errorBound) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := errorBound) measure_Ioc_lt_top.ne).mono'
    hf.aestronglyMeasurable (ae_of_all _ h)

private lemma difference_integral {d U : ℝ} (hd : 0 ≤ d) (hU : d ≤ U) :
    (∫ t in (0 : ℝ)..U, (thetaError - delayed d) t) =
      ((∫ t in (U - d)..U, normalizedThetaError t : ℝ) : ℂ) := by
  have hi := bounded_integrable measurable_error error_bound
  have hj := bounded_integrable (measurable_delayed d) (delay_bound d)
  have h₁ : (∫ t in (0 : ℝ)..d, delayed d t) = 0 := by
    rw [intervalIntegral.integral_of_le hd]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun t ht ↦ indicator_of_notMem (show t ∉ Ioi d from ht.2.not_gt) _
  have h₂ : (∫ t in d..U, delayed d t) = ∫ t in (0 : ℝ)..(U - d), thetaError t := by
    calc
      _ = ∫ t in d..U, thetaError (t - d) := by
        rw [intervalIntegral.integral_of_le hU, intervalIntegral.integral_of_le hU]
        apply setIntegral_congr_fun measurableSet_Ioc
        exact fun t ht ↦ indicator_of_mem (show t ∈ Ioi d from ht.1) _
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right, sub_self]
  change (∫ t in (0 : ℝ)..U, thetaError t - delayed d t) = _
  rw [intervalIntegral.integral_sub (hi ..) (hj ..),
    ← intervalIntegral.integral_add_adjacent_intervals (hj 0 d) (hj d U), h₁, zero_add, h₂,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (U - d)) (hi (U - d) U),
    add_sub_cancel_left]
  exact intervalIntegral.integral_ofReal

private lemma difference_kernel {d δ R : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hδR : δ < R) {z : ℂ} (hl : -δ ≤ z.re)
    (hr : z.re ≤ 0) (hi : |z.im| ≤ R) {B : ℝ} (hB : 0 ≤ B)
    (hg : ‖normalizedThetaErrorContinuation z‖ ≤ B) :
    ‖((1 - Complex.exp (-z * d)) * normalizedThetaErrorContinuation z) *
      ((1 + z ^ 2 / (R : ℂ) ^ 2) / z)‖ ≤ (20 * B) * d := by
  by_cases hz : z = 0
  · simp only [hz, neg_zero, zero_mul, Complex.exp_zero, sub_self, norm_zero]
    positivity
  have hz₀ := norm_pos_iff.mpr hz
  have hR := hδ.trans hδR
  have hzsize : ‖z‖ ≤ 2 * R := by
    have hh := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonpos hr] at hh
    linarith
  have hq : ‖z ^ 2 / (R : ℂ) ^ 2‖ ≤ 4 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, norm_of_nonneg hR.le,
      div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hz₀.le hzsize 2]
  have he : ‖1 - Complex.exp (-z * d)‖ ≤ 4 * (d * ‖z‖) := by
    have hm : ‖-z * (d : ℂ)‖ = d * ‖z‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, norm_of_nonneg hd.le, mul_comm]
    by_cases hsmall : ‖-z * (d : ℂ)‖ ≤ 1
    · rw [norm_sub_rev]
      exact (Complex.norm_exp_sub_one_le hsmall).trans (by rw [hm]; nlinarith [mul_pos hd hz₀])
    have hreal : (-z * (d : ℂ)).re ≤ 1 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_right (by linarith : -z.re ≤ δ) hd.le).trans
        ((mul_le_mul hδ' hd' hd.le zero_le_one).trans_eq (one_mul (1 : ℝ)))
    have hnorm := norm_sub_le (1 : ℂ) (Complex.exp (-z * d))
    rw [norm_one, Complex.norm_exp] at hnorm
    rw [hm] at hsmall
    linarith [exp_one_lt_d9, exp_le_exp.mpr hreal]
  rw [norm_mul, norm_mul, norm_div]
  calc
    _ ≤ (4 * (d * ‖z‖) * B) * ((1 + 4) / ‖z‖) := by
      gcongr
      simpa only [norm_one] using (norm_add_le (1 : ℂ) _).trans (add_le_add_right hq ‖(1 : ℂ)‖)
    _ = _ := by field_simp; ring

private lemma short_integral_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ U : ℝ, T ≤ U → |∫ t in (U - 1 / T)..U, normalizedThetaError t| ≤ C / T ^ 2 := by
  obtain ⟨a, B, ha, ha', hB, hstrip⟩ := extension_strip
  let K := 20 * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨40 * errorBound + 4 * K, by linarith [errorBound_pos], ?_⟩
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < a / 12 by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (4 : ℝ)] with T hs hT U hU
  let R := T ^ 2
  let d := 1 / T
  let δ := 1 / √T
  have hT₀ : 0 < T := by linarith
  have hU₀ : 0 < U := hT₀.trans_le hU
  have hs₀ := sqrt_pos.mpr hT₀
  have hTlog := log_nonneg (by linarith : 1 ≤ T)
  rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _), norm_of_nonneg hTlog] at hs
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := (div_le_one₀ hT₀).mpr (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := (div_le_one₀ hs₀).mpr (by nlinarith [sq_sqrt hT₀.le])
  have hδR : δ < R := by dsimp [R]; nlinarith
  have hr : 0 < R := hδ.trans hδR
  have hlogR : log (4 + R) ≤ 3 * log T := by
    rw [← show log (T ^ 3) = 3 * log T by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    dsimp [R]; nlinarith [mul_le_mul_of_nonneg_right hT (sq_nonneg T)]
  have hwidth {z : ℂ} (hi : |z.im| ≤ R) : δ ≤ a / (4 * log (height z.im)) := by
    have hlog := log_height z.im
    rw [show δ = 1 / √T from rfl, div_le_div_iff₀ hs₀ (by linarith)]
    have hh : log (height z.im) ≤ log (4 + R) := log_le_log
      (by unfold height; positivity) (by unfold height; linarith)
    linarith
  let G (z : ℂ) := (1 - Complex.exp (-z * d)) * normalizedThetaErrorContinuation z
  have had (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (-w * d)) z :=
    analyticAt_const.sub ((analyticAt_id.neg.mul analyticAt_const).cexp)
  have hnew := newman_tauberian_bound (thetaError - delayed d) (2 * errorBound)
    (measurable_error.sub (measurable_delayed d)).aestronglyMeasurable
    (by linarith [errorBound_pos])
    (fun t _ ↦ (norm_sub_le ..).trans (by linarith [error_bound t, delay_bound d t]))
    G (fun _ hh ↦ delayed_transform hd.le hh) R δ (K * d) U hδ hδR (by positivity) hU₀
    (fun z hl _ hi ↦ (had z).mul (by
      rcases le_total z.re 0 with h | h
      · exact (hstrip z (by linarith [hwidth hi]) h).1
      · exact normalizedThetaErrorContinuation_analyticOn z h))
    (fun z hl hr hi _ ↦ difference_kernel hd hd' hδ hδ' hδR hl hr hi hB
      (hstrip z (by linarith [hwidth hi]) hr).2)
  rw [difference_integral hd.le (by linarith)] at hnew
  simp only [G, neg_zero, zero_mul, Complex.exp_zero, sub_self, zero_sub, norm_neg,
    Complex.norm_real, norm_eq_abs] at hnew
  have he : exp (-δ * U) ≤ 1 / T ^ 3 := by
    rw [neg_mul, exp_neg, one_div, inv_le_inv₀ (exp_pos _) (pow_pos hT₀ _),
      ← log_le_iff_le_exp (pow_pos hT₀ _), log_pow, Nat.cast_ofNat]
    have he' : √T ≤ δ * U := by
      dsimp [δ]; rw [one_div_mul_eq_div, le_div_iff₀ hs₀, mul_self_sqrt hT₀.le]
      exact hU
    nlinarith [mul_le_mul_of_nonneg_right ha' hs₀.le]
  have hconst : 1 ≤ 2 * Real.pi := by linarith [two_le_pi]
  refine (le_mul_of_one_le_left (abs_nonneg _) hconst).trans (hnew.trans ?_)
  calc
    _ ≤ 20 * (2 * errorBound) / R + 2 * (K * d) / T + 2 * R * (K * d) * (1 / T ^ 3) := by
      gcongr
    _ = _ := by dsimp only [d, R]; field_simp; ring

private lemma slow_decrease {t u : ℝ} (htu : t ≤ u) :
    normalizedThetaError t ≤ normalizedThetaError u + (errorBound + 1) * (u - t) := by
  let a := Chebyshev.theta (exp t) * exp (-t)
  have ha : 0 ≤ a := mul_nonneg (theta_nonneg _) (exp_pos _).le
  have hab : a ≤ errorBound + 1 := by
    have h := (abs_le.mp (abs_normalizedThetaError_le t)).2
    change a - 1 ≤ errorBound at h
    linarith
  have hmono := mul_le_mul_of_nonneg_right (theta_mono (exp_le_exp.mpr htu)) (exp_pos (-u)).le
  have he : a * exp (t - u) = theta (exp t) * exp (-u) := by
    dsimp [a]; rw [mul_assoc, ← exp_add]; ring_nf
  have hs := mul_le_mul_of_nonneg_left (add_one_le_exp (t - u)) ha
  rw [he] at hs
  change a - 1 ≤ _ - 1 + _
  linarith [mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr htu)]

private lemma error_on_log_scale : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ T : ℝ in atTop, |normalizedThetaError T| ≤ C / T := by
  obtain ⟨A, hA, hint⟩ := short_integral_bound
  let B := errorBound + 1
  have hB : 0 < B := by dsimp [B]; linarith [errorBound_pos]
  refine ⟨A + B, by positivity, ?_⟩
  have hi (u v : ℝ) : IntervalIntegrable normalizedThetaError volume u v := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := errorBound) measure_Ioc_lt_top.ne).mono'
      measurable_normalizedThetaError.aestronglyMeasurable
      (ae_of_all _ abs_normalizedThetaError_le)
  filter_upwards [hint, eventually_gt_atTop (1 : ℝ)] with T h hT
  let d := 1 / T
  have hd : 0 < d := by dsimp [d]; positivity
  have hr := h (T + d) (by linarith)
  change |∫ t in (T + d - d)..(T + d), normalizedThetaError t| ≤ A / T ^ 2 at hr
  rw [add_sub_cancel_right] at hr
  have hl := h T le_rfl
  have hr' := intervalIntegral.integral_mono_on (show T ≤ T + d by linarith)
    (intervalIntegrable_const (c := normalizedThetaError T - B * d)) (hi T (T + d))
    (fun t ht ↦ by linarith [slow_decrease ht.1, mul_le_mul_of_nonneg_left ht.2 hB.le])
  have hl' := intervalIntegral.integral_mono_on (show T - d ≤ T by linarith) (hi (T - d) T)
    (intervalIntegrable_const (c := normalizedThetaError T + B * d))
    (fun t ht ↦ by linarith [slow_decrease ht.2, mul_le_mul_of_nonneg_left ht.1 hB.le])
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hr'
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hl'
  have hAd : A / T ^ 2 = A * d ^ 2 := by dsimp [d]; ring
  rw [hAd] at hr hl
  change |∫ t in (T - d)..T, normalizedThetaError t| ≤ _ at hl
  rw [show (A + B) / T = (A + B) * d by dsimp [d]; ring, ← mul_le_mul_iff_right₀ hd,
    ← abs_of_pos hd, ← abs_mul, abs_of_pos hd, abs_le]
  constructor <;> linarith [(abs_le.mp hl).1, (abs_le.mp hr).2]

private lemma prime_density : ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ x : ℝ in atTop, |density 1 x - 1| ≤ C / log x := by
  obtain ⟨A, hA, h⟩ := error_on_log_scale
  obtain ⟨B, hB, hπ⟩ := primeCounting_sub_theta_div_log_isBigO.exists_pos
  refine ⟨1 + B + A, by linarith, ?_⟩
  filter_upwards [hπ.bound, tendsto_log_atTop.eventually h, eventually_gt_atTop (1 : ℝ)]
    with x hp ht hx
  have hx₀ : 0 < x := by linarith
  have hL := log_pos hx
  change |theta (exp (log x)) * exp (-log x) - 1| ≤ A / log x at ht
  rw [exp_neg, exp_log hx₀, ← div_eq_mul_inv] at ht
  rw [norm_eq_abs, norm_of_nonneg (by positivity)] at hp
  have he := card_primesUpTo x
  rw [primesUpTo, Nat.primesLE_card_eq_primeCounting] at he
  rw [he] at hp
  rw [show density 1 x - 1 =
      (tally 1 x - theta x / log x) * (log x / x) + (theta x / x - 1) by
      unfold density; field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (div_pos hL hx₀)]
  calc
    _ ≤ (B * (x / log x ^ 2)) * (log x / x) + A / log x := by gcongr
    _ = (B + A) / log x := by field_simp
    _ ≤ _ := by gcongr; linarith

end PrimeEstimate

private lemma difference_of_density_bounds
    (hp : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x : ℝ in atTop, |density 1 x - 1| ≤ C / log x)
    (hs : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
      |density 2 (tally 1 x) - density 2 x| ≤ B * log (log x) / log x) :
    (fun x => (countAt 1 2 x : ℝ) - countAt 2 1 x - scale x * log (log (log x)))
      =O[atTop] scale := by
  obtain ⟨A, ha, hp⟩ := hp
  obtain ⟨B, hb, hs⟩ := hs
  obtain ⟨D, hd, hw⟩ := density_two_coarse
  let C := A + B + D
  have hca : A ≤ C := by dsimp [C]; linarith
  have hcb : B ≤ C := by dsimp [C]; linarith
  have hcd : D ≤ C := by dsimp [C]; linarith
  have hc := ha.trans hca
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    tendsto_log_atTop
  apply IsBigO.of_bound (20 * C + 60)
  filter_upwards [hp, hs, hw, (tally_atTop infinite_primes_two).eventually hp,
    eventually_gt_atTop (1 : ℝ), hsmall.bound zero_lt_one,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2 * C + 8)]
    with x hpx hsx hwx hpS hx hsmall hl
  change 2 * C + 8 ≤ log (log x) at hl
  have hL := log_pos hx
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log (log x) := by linarith
  simp only [Function.comp_apply, rpow_ofNat, rpow_one, norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg hL.le, one_mul] at hsmall
  have hu := hpx.trans (div_le_div_of_nonneg_right hca hL.le)
  have hv := hwx.trans hcd
  have hlogs := normalized_logs hx hc hl hu hv
  have he (k : ℕ) : x / log x * density k x = tally k x := by
    unfold density; field_simp
  rw [he, he] at hlogs
  obtain ⟨hP, hS, hM, hN, hD⟩ := hlogs
  have hN₀ : 0 < log (tally 2 x) := by
    nlinarith [(abs_le.mp hN).1, mul_nonneg hl₀.le (show 0 ≤ log (log x) - 4 by linarith)]
  have hM₀ : 0 < log (tally 1 x) := by
    nlinarith [(abs_le.mp hM).1, mul_nonneg hl₀.le (show 0 ≤ log (log x) - 4 by linarith)]
  have hden : log x ≤ 2 * log (tally 2 x) := by
    nlinarith [(abs_le.mp hN).1, mul_nonneg hl₀.le (show 0 ≤ log (log x) - 4 by linarith)]
  have hz : |density 1 (tally 2 x) - 1| ≤ 2 * C / log x := hpS.trans (by
    rw [div_le_div_iff₀ hN₀ hL]
    calc
      _ ≤ C * (2 * log (tally 2 x)) := by gcongr
      _ = _ := by ring)
  have H := composition_error hc hl hsmall ⟨log_nonneg (by linarith), log_le_self hl₀.le⟩
    hM hN hD hu hv (hsx.trans (by gcongr)) hz
  have hscale : 0 < scale x := by unfold scale; positivity
  rw [tally_pair infinite_primes_one hx₀.le, tally_pair infinite_primes_two hx₀.le,
    norm_eq_abs, norm_of_nonneg hscale.le]
  apply (div_le_iff₀ hscale).mp
  rw [← abs_of_pos hscale, ← abs_div, abs_of_pos hscale]
  convert H using 2
  unfold density scale
  field_simp

@[expose] public section

/-- **Primes of semiprime index eventually outnumber semiprimes of prime index.** A semiprime is
a product of exactly two primes counted with multiplicity. Let $p_i$ denote the $i$th prime
($p_1 = 2$) and $s_i$ the $i$th semiprime ($s_1 = 4$). For real $x$ let $N_{1,2}(x)$ be the number
of primes $p_i \le x$ whose index $i$ is a semiprime, and $N_{2,1}(x)$ the number of semiprimes
$s_i \le x$ whose index $i$ is prime. Then $N_{2,1}(x) < N_{1,2}(x)$ for all sufficiently large
$x$, and, with $\log$ the natural logarithm, as $x \to \infty$
$$
N_{1,2}(x) - N_{2,1}(x) = \frac{x \log \log x \, \log \log \log x}{\log^3 x} +
O\left( \frac{x \log \log x}{\log^3 x} \right).
$$

This is the form
$\frac{x \log \log x \, \log \log \log x}{\log^3 x} (1 + O(1 / \log \log \log x))$ with the main
factor multiplied out.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Corollary 1 (`integers-2024-A99-cor-1`). -/
public theorem primes_of_semiprime_index_count_sub_semiprimes_of_prime_index :
    (∀ᶠ x : ℝ in atTop,
      Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 2 [1] ∧ (n : ℝ) ≤ x} <
        Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x}) ∧
    (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 1 [2] ∧ (n : ℝ) ≤ x} : ℝ) -
        Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet 2 [1] ∧ (n : ℝ) ≤ x} -
        x * Real.log (Real.log x) * Real.log (Real.log (Real.log x)) / Real.log x ^ 3)
      =O[atTop] fun x => x * Real.log (Real.log x) / Real.log x ^ 3
    := by
  suffices h :
      (fun x => (countAt 1 2 x : ℝ) - countAt 2 1 x - scale x * log (log (log x)))
        =O[atTop] scale by
    refine ⟨eventually_lt_of_remainder _ _ h, ?_⟩
    convert h using 2
    dsimp only [countAt, scale]
    ring
  obtain ⟨A, ha, hA⟩ := PrimeEstimate.prime_density
  exact difference_of_density_bounds ⟨A, ha, hA⟩ (density_shift ha hA)

end

end MetaMathlibExt
