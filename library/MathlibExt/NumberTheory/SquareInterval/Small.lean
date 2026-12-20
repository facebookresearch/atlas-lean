/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates

/-!
# Finite Mertens product bounds

A finite check uses fixed-point enclosures of the prime product and bounds the
logarithm using the binary logarithm of a natural power.
-/

namespace Nat.SquareInterval

open Finset
open MetaMathlibExt.ExplicitPrimeEstimates (primeFlag primeFlag_eq)

private def densityScale : ℕ := 10 ^ 10

private def enclosesDensity (n : ℕ) (bounds : ℕ × ℕ) : Prop :=
  (bounds.1 : ℝ) ≤ densityScale * density n ∧ densityScale * density n ≤ (bounds.2 : ℝ)

/-- Multiply the scaled endpoints by `n / (n + 1)`, rounding outwards. -/
private def roundDensity (n : ℕ) (bounds : ℕ × ℕ) : ℕ × ℕ :=
  (bounds.1 * n / (n + 1), (bounds.2 * n + n) / (n + 1))

private lemma enclosesDensity_round {n : ℕ} {bounds : ℕ × ℕ} (hp : (n + 1).Prime)
    (hb : enclosesDensity n bounds) : enclosesDensity (n + 1) (roundDensity n bounds) := by
  obtain ⟨hl, hu⟩ := hb
  have hpos : 0 < (n + 1 : ℝ) := by positivity
  have hfactor : 1 - 1 / (n + 1 : ℝ) = (n : ℝ) / (n + 1) := by
    field_simp
    ring
  have hd : density (n + 1) = density n * ((n : ℝ) / (n + 1)) := by
    unfold density
    rw [primesLE_succ, ite_eq_left hp, prod_insert (notMem_primesLE n), Nat.cast_add, Nat.cast_one,
      hfactor, mul_comm]
  have hlow := Nat.div_mul_le_self (bounds.1 * n) (n + 1)
  have hhigh : bounds.2 * n ≤ ((bounds.2 * n + n) / (n + 1)) * (n + 1) := by
    have h := Nat.lt_mul_div_succ (bounds.2 * n + n) (Nat.succ_pos n)
    change bounds.2 * n + n < (n + 1) * (((bounds.2 * n + n) / (n + 1)) + 1) at h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n + 1)] at h
    omega
  have hlow' : ((roundDensity n bounds).1 : ℝ) ≤ (bounds.1 : ℝ) * ((n : ℝ) / (n + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    exact_mod_cast hlow
  have hhigh' : (bounds.2 : ℝ) * ((n : ℝ) / (n + 1)) ≤ ((roundDensity n bounds).2 : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    exact_mod_cast hhigh
  unfold enclosesDensity
  rw [hd, ← mul_assoc]
  exact ⟨hlow'.trans (mul_le_mul_of_nonneg_right hl (by positivity)),
    (mul_le_mul_of_nonneg_right hu (by positivity)).trans hhigh'⟩

private def logIndex (n : ℕ) : ℕ := Nat.log2 ((n + 1) ^ 64)

private lemma log_bounds (n : ℕ) :
    693 * (logIndex n : ℝ) ≤ 64000 * Real.log (n + 1 : ℝ) ∧
      64000 * Real.log (n + 1 : ℝ) ≤ 694 * ((logIndex n : ℝ) + 1) := by
  have hk : logIndex n = Nat.log 2 ((n + 1) ^ 64) := Nat.log2_eq_log_two
  have hl : (2 : ℕ) ^ logIndex n ≤ (n + 1) ^ 64 := by
    rw [hk]
    exact Nat.pow_log_le_self 2 (pow_ne_zero 64 (Nat.succ_ne_zero n))
  have hu : (n + 1) ^ 64 ≤ (2 : ℕ) ^ (logIndex n + 1) := by
    rw [hk]
    exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) ((n + 1) ^ 64)).le
  have hl' := Nat.cast_le (α := ℝ).2 hl
  have hu' := Nat.cast_le (α := ℝ).2 hu
  push_cast at hl' hu'
  have hlogl := Real.log_le_log (by positivity) hl'
  have hlogu := Real.log_le_log (by positivity) hu'
  simp only [Real.log_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hlogl hlogu
  have h2l : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2u : Real.log 2 ≤ (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hk0 : 0 ≤ (logIndex n : ℝ) + 1 := by positivity
  constructor
  · linarith only [hlogl, mul_le_mul_of_nonneg_left h2l (Nat.cast_nonneg (logIndex n))]
  · linarith only [hlogu, mul_le_mul_of_nonneg_left h2u hk0]

private abbrev densityLogCheck (n : ℕ) (bounds : ℕ × ℕ) : Prop :=
  518 * 64 * densityScale ≤ bounds.1 * 693 * logIndex n ∧
    bounds.2 * 694 * (logIndex n + 1) ≤ 585 * 64 * densityScale

private abbrev densityLogBounds (n : ℕ) : Prop :=
  0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585

private lemma densityLogCheck_sound {n : ℕ} {bounds : ℕ × ℕ}
    (hb : enclosesDensity n bounds) (hc : densityLogCheck n bounds) : densityLogBounds n := by
  obtain ⟨hl, hu⟩ := hb
  obtain ⟨hlogl, hlogu⟩ := log_bounds n
  obtain ⟨hcl, hcu⟩ := hc
  have hcl' : 518 * 64 * (densityScale : ℝ) ≤ (bounds.1 : ℝ) * (693 * (logIndex n : ℝ)) := by
    rw [← mul_assoc]
    exact_mod_cast hcl
  have hcu' : (bounds.2 : ℝ) * (694 * ((logIndex n : ℝ) + 1)) ≤ 585 * 64 * (densityScale : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast hcu
  have hlog0 : 0 ≤ Real.log (n + 1 : ℝ) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hlow := hcl'.trans (mul_le_mul hl hlogl (by positivity) ((Nat.cast_nonneg _).trans hl))
  have hhigh := (mul_le_mul hu hlogu (by positivity) (Nat.cast_nonneg _)).trans hcu'
  norm_num [densityScale] at hlow hhigh
  constructor
  · nlinarith only [hlow]
  · nlinarith only [hhigh]

/-- Check the current cutoff if its successor is prime, then include that prime in the product. -/
private def scanStep (n : ℕ) (bounds : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if primeFlag (n + 1) = 1 then
    if 10 ≤ n ∧ ¬ densityLogCheck n bounds then none else some (roundDensity n bounds)
  else some bounds

private lemma scanStep_sound {n : ℕ} {bounds next : ℕ × ℕ} (hn : n < 65536)
    (hb : enclosesDensity n bounds) (h : scanStep n bounds = some next) :
    enclosesDensity (n + 1) next ∧ (10 ≤ n → (n + 1).Prime → densityLogBounds n) := by
  have he := primeFlag_eq (p := n + 1) (by omega)
  by_cases hp : (n + 1).Prime
  · by_cases hc : 10 ≤ n ∧ ¬ densityLogCheck n bounds
    · rw [scanStep, he, ite_eq_left hp, ite_eq_left rfl, ite_eq_left hc] at h
      contradiction
    · rw [scanStep, he, ite_eq_left hp, ite_eq_left rfl, ite_eq_right hc,
        Option.some.injEq] at h
      subst next
      exact ⟨enclosesDensity_round hp hb, fun hn' _ =>
        densityLogCheck_sound hb (not_not.mp (fun h' => hc ⟨hn', h'⟩))⟩
  · rw [scanStep, he, ite_eq_right hp, ite_eq_right (by decide : ¬(0 : ℕ) = 1),
      Option.some.injEq] at h
    subst next
    exact ⟨by simpa only [enclosesDensity, density, primesLE_succ, ite_eq_right hp] using hb,
      fun _ hp' => (hp hp').elim⟩

/-- Scan `2 ^ k` cutoffs starting at `n`. Halving the block keeps the recursion shallow. -/
private def scan : ℕ → ℕ → (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, n, bounds => scanStep n bounds
  | k + 1, n, bounds =>
    match scan k n bounds with
    | none => none
    | some middle => scan k (n + 2 ^ k) middle

private lemma scan_sound {k n : ℕ} {bounds next : ℕ × ℕ} (hn : n + 2 ^ k ≤ 65536)
    (hb : enclosesDensity n bounds) (h : scan k n bounds = some next) :
    enclosesDensity (n + 2 ^ k) next ∧
      ∀ i, n ≤ i → i < n + 2 ^ k → 10 ≤ i → (i + 1).Prime → densityLogBounds i := by
  induction k generalizing n bounds next with
  | zero =>
    obtain ⟨he, hc⟩ := scanStep_sound (by simpa using hn) hb h
    refine ⟨he, fun i hil hiu hi hp => ?_⟩
    have : i = n := by simp only [pow_zero] at hiu; omega
    subst i
    exact hc hi hp
  | succ k ih =>
    have hend : n + 2 ^ (k + 1) = (n + 2 ^ k) + 2 ^ k := by rw [pow_succ]; omega
    rw [hend] at hn ⊢
    cases hm : scan k n bounds with
    | none =>
      rw [scan, hm] at h
      contradiction
    | some middle =>
      obtain ⟨hm', hl⟩ := ih ((Nat.le_add_right _ _).trans hn) hb hm
      have hr : scan k (n + 2 ^ k) middle = some next := by simpa only [scan, hm] using h
      obtain ⟨he, hu⟩ := ih hn hm' hr
      refine ⟨he, fun i hil hiu hi hp => ?_⟩
      by_cases hsplit : i < n + 2 ^ k
      · exact hl i hil hsplit hi hp
      · exact hu i (le_of_not_gt hsplit) hiu hi hp

private lemma initial_enclosure : enclosesDensity 0 (densityScale, densityScale) := by
  simp [enclosesDensity, density, primesLE_zero]

private lemma scan_append (k : ℕ) {n : ℕ} {bounds next : ℕ × ℕ} (middle : ℕ × ℕ)
    (hl : scan k n bounds = some middle)
    (hr : scan k (n + 2 ^ k) middle = some next) :
    scan (k + 1) n bounds = some next := by
  simpa only [scan, hl] using hr

private lemma scan1 :
    scan 12 0 (10000000000, 10000000000) = some (673567053, 673567544) := by decide +kernel

private lemma scan2 :
    scan 12 4096 (673567053, 673567544) = some (622499295, 622500207) := by decide +kernel

private lemma scan3 :
    scan 12 8192 (622499295, 622500207) = some (595827308, 595828612) := by decide +kernel

private lemma scan4 :
    scan 12 12288 (595827308, 595828612) = some (578044447, 578046136) := by decide +kernel

private lemma scan5 :
    scan 12 16384 (578044447, 578046136) = some (565221282, 565223334) := by decide +kernel

private lemma scan6 :
    scan 12 20480 (565221282, 565223334) = some (554926542, 554928965) := by decide +kernel

private lemma scan7 :
    scan 12 24576 (554926542, 554928965) = some (546669300, 546672080) := by decide +kernel

private lemma scan8 :
    scan 12 28672 (546669300, 546672080) = some (539802755, 539805883) := by decide +kernel

private lemma scan9 :
    scan 12 32768 (539802755, 539805883) = some (533685242, 533688719) := by decide +kernel

private lemma scan10 :
    scan 12 36864 (533685242, 533688719) = some (528491393, 528495216) := by decide +kernel

private lemma scan11 :
    scan 12 40960 (528491393, 528495216) = some (523711987, 523716163) := by decide +kernel

private lemma scan12 :
    scan 12 45056 (523711987, 523716163) = some (519580803, 519585318) := by decide +kernel

private lemma scan13 :
    scan 12 49152 (519580803, 519585318) = some (515725699, 515730557) := by decide +kernel

private lemma scan14 :
    scan 12 53248 (515725699, 515730557) = some (512176468, 512181673) := by decide +kernel

private lemma scan15 :
    scan 12 57344 (512176468, 512181673) = some (509034513, 509040052) := by decide +kernel

private lemma scan16 :
    scan 12 61440 (509034513, 509040052) = some (506129632, 506135504) := by decide +kernel

-- Each leaf checks 4096 cutoffs. The internal nodes compose the checked enclosures.
private lemma scan_all :
    scan 16 0 (densityScale, densityScale) = some (506129632, 506135504) := by
  refine scan_append 15 (539802755, 539805883) ?_ ?_
  · refine scan_append 14 (578044447, 578046136) ?_ ?_
    · refine scan_append 13 (622499295, 622500207) ?_ ?_
      · refine scan_append 12 (673567053, 673567544) ?_ ?_
        · exact scan1
        · exact scan2
      · refine scan_append 12 (595827308, 595828612) ?_ ?_
        · exact scan3
        · exact scan4
    · refine scan_append 13 (554926542, 554928965) ?_ ?_
      · refine scan_append 12 (565221282, 565223334) ?_ ?_
        · exact scan5
        · exact scan6
      · refine scan_append 12 (546669300, 546672080) ?_ ?_
        · exact scan7
        · exact scan8
  · refine scan_append 14 (519580803, 519585318) ?_ ?_
    · refine scan_append 13 (528491393, 528495216) ?_ ?_
      · refine scan_append 12 (533685242, 533688719) ?_ ?_
        · exact scan9
        · exact scan10
      · refine scan_append 12 (523711987, 523716163) ?_ ?_
        · exact scan11
        · exact scan12
    · refine scan_append 13 (512176468, 512181673) ?_ ?_
      · refine scan_append 12 (515725699, 515730557) ?_ ?_
        · exact scan13
        · exact scan14
      · refine scan_append 12 (509034513, 509040052) ?_ ?_
        · exact scan15
        · exact scan16

/-- For `10 ≤ n < 65536` with `n + 1` prime, the product of `density n` and `log (n + 1)`
lies in the closed interval `[0.518, 0.585]`. -/
public theorem small_density_log (n : ℕ) (hn : 10 ≤ n) (hlt : n < 65536) (hp : (n + 1).Prime) :
    0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585 :=
  (scan_sound (by decide) initial_enclosure scan_all).2 n (Nat.zero_le n) hlt hn hp

end Nat.SquareInterval
