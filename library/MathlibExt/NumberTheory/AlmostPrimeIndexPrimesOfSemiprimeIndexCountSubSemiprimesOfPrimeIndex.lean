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
import MathlibExt.NumberTheory.PrimeCounting.TwoTermPrimeCount
import MathlibExt.NumberTheory.PrimeCounting.TwoTermSemiprimeCount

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

private lemma tally_one (x : ℝ) : tally 1 x = Nat.primeCounting ⌊x⌋₊ := by
  simp only [tally, almostPrimeCounting_eq_count, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range, Nat.isAlmostPrime_one_iff]

/-- The prime number theorem with error `O(1 / log x)` as `x → ∞`, for the prime count
normalized by `log x / x`. -/
private lemma prime_density : ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ x : ℝ in atTop, |density 1 x - 1| ≤ C / log x := by
  obtain ⟨C, hC, h⟩ := primeCounting_two_terms
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually h, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with x hh hL hx
  have hL₀ : 0 < log x := by linarith
  rw [exp_log hx, ← tally_one] at hh
  rw [show density 1 x - 1 = (tally 1 x - x * (1 / log x + 1 / log x ^ 2)) * (log x / x) +
      1 / log x by unfold density; field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (div_pos hL₀ hx), abs_of_pos (one_div_pos.mpr hL₀), add_div]
  gcongr
  calc
    _ ≤ C * (x / log x ^ 3) * (log x / x) := by gcongr
    _ = C / log x / log x := by field_simp
    _ ≤ _ := div_le_self (by positivity) hL

/-- The semiprime count, normalized by `log x / x`, is `log (log x)` plus the Meissel–Mertens
constant, up to `O(log (log x) / log x)` as `x → ∞`. -/
private lemma density_two : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
    |density 2 x - (log (log x) + meisselMertensConstant)| ≤ B * log (log x) / log x := by
  obtain ⟨C, hC, h⟩ := semiprime_count_two_terms
  let c := meisselMertensConstant - 1 - eulerMascheroniConstant -
    ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))
  refine ⟨C + 2, by linarith, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually h, tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop |c|,
    eventually_gt_atTop (0 : ℝ)] with x hh hL hc hx
  change |c| ≤ log (log x) at hc
  have hL₀ : 0 < log x := by linarith
  have hl := (abs_nonneg c).trans hc
  rw [exp_log hx] at hh
  change |tally 2 x - x / log x * (log (log x) + meisselMertensConstant +
    (log (log x) + c) / log x)| ≤ _ at hh
  rw [show density 2 x - (log (log x) + meisselMertensConstant) =
      (tally 2 x - x / log x * (log (log x) + meisselMertensConstant +
        (log (log x) + c) / log x)) * (log x / x) + (log (log x) + c) / log x by
    unfold density; field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (div_pos hL₀ hx), abs_div, abs_of_pos hL₀, add_mul,
    add_div (C * log (log x))]
  gcongr
  · calc
      _ ≤ C * (x * log (log x) / log x ^ 3) * (log x / x) := by gcongr
      _ = C * log (log x) / log x / log x := by field_simp
      _ ≤ _ := div_le_self (by positivity) hL
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩

private lemma density_two_coarse : ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ x : ℝ in atTop, |density 2 x - log (log x)| ≤ C := by
  obtain ⟨B, hB, h⟩ := density_two
  refine ⟨B + |meisselMertensConstant|, by linarith [abs_nonneg meisselMertensConstant], ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hh hx
  have hL := log_pos hx
  have hle : B * log (log x) / log x ≤ B := by
    rw [div_le_iff₀ hL]; gcongr; exact log_le_self (by linarith)
  rw [show density 2 x - log (log x) = density 2 x - (log (log x) + meisselMertensConstant) +
    meisselMertensConstant by ring]
  exact (abs_add_le ..).trans (by linarith)

private lemma log_log_sq_le : ∀ᶠ x : ℝ in atTop, log (log x) ^ 2 ≤ log x := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    tendsto_log_atTop).bound zero_lt_one, eventually_gt_atTop (1 : ℝ)] with x hs hx
  simpa only [Function.comp_apply, rpow_ofNat, rpow_one, norm_of_nonneg (sq_nonneg _),
    norm_of_nonneg (log_pos hx).le, one_mul] using hs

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
  obtain ⟨B, hB, h⟩ := density_two
  refine ⟨5 * B + 4, by linarith, ?_⟩
  filter_upwards [h, (tally_atTop infinite_primes_one).eventually h, hp, log_log_sq_le,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2 * A + 8),
    eventually_gt_atTop (1 : ℝ)] with x h₁ h₂ h₃ hs hl hx
  change 2 * A + 8 ≤ log (log x) at hl
  have hL := log_pos hx
  have hl₀ : 0 < log (log x) := by linarith
  have hlogs := (normalized_logs hx ha hl h₃ (v := log (log x)) (by simp; linarith)).2.2.1
  rw [show x / log x * density 1 x = tally 1 x by unfold density; field_simp] at hlogs
  set M := log (tally 1 x)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlogs
  have hML : log x / 2 ≤ M := by nlinarith
  have hM : 0 < M := by linarith
  have hlogM := (abs_le.mp (log_of_comparable hL ⟨hML, by nlinarith⟩)).2
  have h₂' : B * log M / M ≤ 4 * B * log (log x) / log x := by
    rw [div_le_div_iff₀ hM hL]
    calc
      _ ≤ B * (2 * log (log x)) * (2 * M) := by gcongr <;> linarith
      _ = _ := by ring
  have hdiff : |log M - log (log x)| ≤ 4 * log (log x) / log x := by
    rw [abs_le]
    constructor
    · have hh := log_le_sub_one_of_pos (div_pos hL hM)
      rw [log_div hL.ne' hM.ne', div_sub_one hM.ne'] at hh
      have : (log x - M) / M ≤ 4 * log (log x) / log x := by
        rw [div_le_div_iff₀ hM hL]; nlinarith
      linarith
    · have hh := log_le_sub_one_of_pos (div_pos hM hL)
      rw [log_div hM.ne' hL.ne', div_sub_one hL.ne'] at hh
      exact hh.trans (by gcongr; linarith)
  rw [show (5 * B + 4) * log (log x) / log x = 4 * B * log (log x) / log x +
    B * log (log x) / log x + 4 * log (log x) / log x by ring, abs_le]
  constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp hdiff]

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
  apply IsBigO.of_bound (20 * C + 60)
  filter_upwards [hp, hs, hw, (tally_atTop infinite_primes_two).eventually hp,
    eventually_gt_atTop (1 : ℝ), log_log_sq_le,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2 * C + 8)]
    with x hpx hsx hwx hpS hx hsmall hl
  change 2 * C + 8 ≤ log (log x) at hl
  have hL := log_pos hx
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log (log x) := by linarith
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
  obtain ⟨A, ha, hA⟩ := prime_density
  exact difference_of_density_bounds ⟨A, ha, hA⟩ (density_shift ha hA)

end

end MetaMathlibExt
