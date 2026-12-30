/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Bilinear
import Mathlib.Tactic

/-!
# Short factors in progression sums

The discrepancy of a single class is bounded on every prefix. Abel summation handles
the increasing coefficient on the second factor without loss depending on its length.
-/

open Finset Real

namespace MetaMathlibExt.SmoothShiftedPrimes

private lemma range_le {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m < p) (N : ℕ) :
    |∑ n ∈ range N, delta p (m * n)| ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (Nat.le_of_dvd hm h).not_gt hmp
  let a := (m : ZMod p)⁻¹
  have short (k : ℕ) (hk : k ≤ p) :
      ∑ n ∈ range k, delta p (m * n) = (if a.val < k then 1 else 0) - k / (p : ℝ) := by
    unfold delta
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div]
    congr 1
    have eq (n : ℕ) (hn : n ∈ range k) : ((m * n : ℕ) : ZMod p) = 1 ↔ n = a.val := by
      rw [Nat.cast_mul, eq_comm, ← inv_mul_eq_iff_eq_mul₀ hz, mul_one, eq_comm]
      change (n : ZMod p) = a ↔ _
      rw [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast, Nat.mod_eq_of_lt
        ((mem_range.mp hn).trans_le hk)]
    calc
      _ = ∑ n ∈ range k, if n = a.val then (1 : ℝ) else 0 :=
        sum_congr rfl fun n hn ↦ by simp only [eq n hn]
      _ = _ := by simp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have full : ∑ n ∈ range p, delta p (m * n) = 0 := by
    rw [short p le_rfl, ite_eq_left a.val_lt, div_self hp'.ne', sub_self]
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N ≤ p
    · rw [short N h]
      have h₁ : (N : ℝ) / p ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast h)
      have h₂ : 0 ≤ (N : ℝ) / p := by positivity
      split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [sum_range_add, full, zero_add]
    simpa [delta, Nat.cast_add, Nat.cast_mul] using ih k (by omega)

private lemma prefix_le {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m < p) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, delta p (m * n)| ≤ 2 := by
  have h := range_le hp hm hmp (N + 1)
  rw [show range (N + 1) = Icc 0 N by ext; simp, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)] at h
  have h₀ := range_le hp hm hmp 1
  rw [sum_range_one] at h₀
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1, (abs_le.mp h₀).2],
    by linarith [(abs_le.mp h).2, (abs_le.mp h₀).1]⟩

private lemma weighted_prefix (f g : ℕ → ℝ) (hf : ∀ k, |∑ n ∈ Ioc 0 k, f n| ≤ 2)
    (hg : Monotone g) (h₀ : 0 ≤ g 0) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, g n * f n| ≤ 4 * g N := by
  have h (k : ℕ) : |(∑ n ∈ Ioc 0 k, g n * f n) - g k * ∑ n ∈ Ioc 0 k, f n| ≤ 2 * g k := by
    induction k with
    | zero => simpa using (show 0 ≤ 2 * g 0 by positivity)
    | succ k ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le k), sum_Ioc_succ_top (Nat.zero_le k)]
      have hdiff := sub_nonneg.mpr (hg (Nat.le_succ k))
      rw [show (∑ n ∈ Ioc 0 k, g n * f n) + g (k + 1) * f (k + 1) -
          g (k + 1) * ((∑ n ∈ Ioc 0 k, f n) + f (k + 1)) =
          ((∑ n ∈ Ioc 0 k, g n * f n) - g k * ∑ n ∈ Ioc 0 k, f n) -
            (g (k + 1) - g k) * ∑ n ∈ Ioc 0 k, f n by ring]
      refine (abs_sub ..).trans
        ((add_le_add ih (show _ ≤ (g (k + 1) - g k) * 2 from ?_)).trans_eq ?_)
      · rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hf k) hdiff
      · ring
  have ha := abs_sub_abs_le_abs_sub (∑ n ∈ Ioc 0 N, g n * f n) (g N * ∑ n ∈ Ioc 0 N, f n)
  have hN := h₀.trans (hg (Nat.zero_le N))
  rw [abs_mul, abs_of_nonneg hN] at ha
  linarith [h N, mul_le_mul_of_nonneg_left (hf N) hN]

/-- For primes `S` in `[P,Q]` with `Q ≥ 1` and `log Q ≤ L`, let `c` vanish above `R`,
where `0 ≤ R < P`, and satisfy `|c m| ≤ L` for `1 ≤ m ≤ M`. If `g` is nondecreasing
with `g 0 ≥ 0` and `g N ≤ L`, the absolute value of the bilinear sum on these prefixes
with kernel `errorWeight S` is at most `4 Q R L³`. -/
public lemma short_le {S : Finset ℕ} {P Q R L : ℝ} {M N : ℕ} {c g : ℕ → ℝ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q) (hQ : 1 ≤ Q)
    (hL : log Q ≤ L) (hR : 0 ≤ R) (hRP : R < P)
    (hs : ∀ m : ℕ, R < (m : ℝ) → c m = 0) (hc : ∀ m ∈ Ioc 0 M, |c m| ≤ L)
    (hg : Monotone g) (h₀ : 0 ≤ g 0) (hgN : g N ≤ L) :
    |box M N c g (errorWeight S)| ≤ 4 * Q * R * L ^ 3 := by
  have hl := (log_nonneg hQ).trans hL
  let B := (Ioc 0 M).filter (fun m : ℕ ↦ (m : ℝ) ≤ R)
  have hcard : (B.card : ℝ) ≤ R := by
    have hsub : B ⊆ Ioc 0 ⌊R⌋₊ := fun m hm ↦
      mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hm).1).1, Nat.le_floor (mem_filter.mp hm).2⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by simpa using Nat.floor_le hR)
  unfold box
  rw [← sum_subset (filter_subset (fun m : ℕ ↦ (m : ℝ) ≤ R) (Ioc 0 M))
    (f := fun m ↦ ∑ n ∈ Ioc 0 N, c m * g n * errorWeight S (m * n))
    (fun m hm h ↦ by simp [hs m (lt_of_not_ge fun he ↦ h (mem_filter.mpr ⟨hm, he⟩))])]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have bound (m : ℕ) (hm : m ∈ B) :
      |∑ n ∈ Ioc 0 N, c m * g n * errorWeight S (m * n)| ≤ Q * (L * L * (4 * L)) := by
    obtain ⟨hm, hmr⟩ := mem_filter.mp hm
    have hpos := (mem_Ioc.mp hm).1
    simp only [errorWeight, mul_sum]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (L * L * (4 * L)) ?_).trans ?_)
    · intro p hp
      obtain ⟨hpr, hpP, hpQ⟩ := hS _ hp
      have hmp : m < p := by exact_mod_cast hmr.trans_lt (hRP.trans_le hpP)
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      simp_rw [show ∀ n, c m * g n * (log p * delta p (m * n)) =
          c m * log p * (g n * delta p (m * n)) by intro; ring, ← mul_sum]
      rw [abs_mul, abs_mul, abs_of_nonneg (log_nonneg hp1)]
      exact mul_le_mul (mul_le_mul (hc m hm) ((log_le_log (by positivity) hpQ).trans hL)
          (log_nonneg hp1) hl)
        ((weighted_prefix _ _ (prefix_le hpr hpos hmp) hg h₀ N).trans (by gcongr))
        (abs_nonneg _) (by positivity)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_le hS hQ) (by positivity)
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [nsmul_eq_mul]
  have hq := zero_le_one.trans hQ
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

end MetaMathlibExt.SmoothShiftedPrimes
