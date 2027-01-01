/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Costs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extracting an almost prime from a weighted sieve

We compare the logarithmic divisor weights and prime-square penalties with the number
of survivors. The comparison uses the upper bound on the logarithm of each survivor.
-/

namespace Nat.SquareInterval

open Finset
open scoped ArithmeticFunction.Omega

private lemma wt_nonneg_of_mem_active {L : ℝ} {k B p : ℕ}
    (hden : 0 < 0.84 * L) (hp : p ∈ active L k B) : 0 ≤ wt L p := by
  have hlog := (mem_filter.mp hp).2.2.le
  exact sub_nonneg.mpr ((div_le_iff₀ hden).2 (by simpa only [one_mul] using hlog))

-- Each active prime dividing this survivor has multiplicity one.
private lemma charge_bound {a h L : ℝ} {k B m : ℕ}
    (hden : 0 < 0.84 * L) (hb : ⌊a + h⌋₊ ≤ B) (hsize : Real.log B ≤ 2 * L)
    (hm : m ∈ rough a h k) (hmpos : 0 < m)
    (hs : ∀ p ∈ active L k B, ¬ p ^ 2 ∣ m) (ho : 4 ≤ Ω m) :
    (1.619 : ℝ) ≤ ∑ p ∈ active L k B, if p ∣ m then wt L p else 0 := by
  obtain ⟨hi, hr⟩ := mem_filter.mp hm
  have hmB := (mem_Ioc.mp hi).2.trans hb
  have hlog : Real.log m ≤ 2 * L :=
    (Real.log_le_log (Nat.cast_pos.mpr hmpos) (Nat.cast_le.mpr hmB)).trans hsize
  have hsum : (∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * wt L p) =
      (Ω m : ℝ) - Real.log m / (0.84 * L) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Real.log_nat_eq_sum_factorization m]
    simp only [Finsupp.sum, support_factorization, Nat.cast_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ ↦ by
      unfold wt
      ring
  calc
    (1.619 : ℝ) ≤ 4 - 2 / 0.84 := by norm_num
    _ ≤ (Ω m : ℝ) - Real.log m / (0.84 * L) := by
      have hratio : Real.log m / (0.84 * L) ≤ 2 / 0.84 := by
        apply (div_le_iff₀ hden).2
        calc
          Real.log m ≤ 2 * L := hlog
          _ = (2 / 0.84) * (0.84 * L) := by ring
      exact sub_le_sub (by exact_mod_cast ho) hratio
    _ = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * wt L p := hsum.symm
    _ ≤ ∑ p ∈ m.primeFactors with p ∈ active L k B, wt L p := by
      rw [sum_filter]
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime, hd, hm0⟩ := mem_primeFactors.mp hp
      by_cases hpa : p ∈ active L k B
      · rw [ite_eq_left hpa]
        have hmult : m.factorization p ≤ 1 := by
          by_contra! hmult
          exact hs p hpa ((hprime.pow_dvd_iff_le_factorization hm0).mpr hmult)
        exact mul_le_of_le_one_left (wt_nonneg_of_mem_active hden hpa) (by exact_mod_cast hmult)
      · rw [ite_eq_right hpa]
        have hkp : k < p := by
          by_contra! hpk
          exact hr p (mem_primesLE.mpr ⟨hpk, hprime⟩) hd
        have hcut : 0.84 * L ≤ Real.log p := by
          by_contra! hpL
          exact hpa (mem_filter.mpr
            ⟨mem_primesLE.mpr ⟨(le_of_mem_primeFactors hp).trans hmB, hprime⟩, hkp, hpL⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) <|
          sub_nonpos.mpr ((le_div_iff₀ hden).2 (by simpa only [one_mul] using hcut))
    _ ≤ _ := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ mem_filter.mpr
          ⟨(mem_filter.mp hp).2, dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩)
        (fun _ hp _ ↦ wt_nonneg_of_mem_active hden (mem_filter.mp hp).1)

/-- Let `a ≥ 0`, `h > 1`, `L = log h`, `⌊a + h⌋₊ ≤ B` and `log B ≤ 2L`. Sum the
weights of active prime divisors over the survivors in `(a, a + h]`, counting each
prime once per survivor. Add `1.619` for each multiple of each active prime square in
the whole interval. If the total is strictly less than `1.619` times the number of
survivors, some survivor has at most three prime factors counted with multiplicity. -/
public theorem weighted_extract {a h L : ℝ} {k B : ℕ}
    (ha : 0 ≤ a) (hh : 1 < h) (hl : L = Real.log h) (hb : ⌊a + h⌋₊ ≤ B)
    (hsize : Real.log B ≤ 2 * L)
    (hw : (∑ p ∈ active L k B, wt L p * (#{m ∈ rough a h k | p ∣ m} : ℝ)) +
      1.619 * (∑ p ∈ active L k B, (#{m ∈ Ioc ⌊a⌋₊ ⌊a + h⌋₊ | p ^ 2 ∣ m} : ℝ)) <
      1.619 * num a h k) :
    ∃ m ∈ rough a h k, Nat.IsAtMostAlmostPrime 3 m := by
  by_contra hnone
  have hden : 0 < 0.84 * L := mul_pos (by norm_num) (hl ▸ Real.log_pos hh)
  have hpenalty : (0 : ℝ) ≤ 1.619 := by norm_num
  let I := Ioc ⌊a⌋₊ ⌊a + h⌋₊
  have hsubset : rough a h k ⊆ I := filter_subset _ _
  have hsquare_nonneg (m p : ℕ) : 0 ≤ (if p ^ 2 ∣ m then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hpointwise : ∀ m ∈ rough a h k,
      (1.619 : ℝ) ≤ (∑ p ∈ active L k B, if p ∣ m then wt L p else 0) +
        1.619 * (∑ p ∈ active L k B, if p ^ 2 ∣ m then (1 : ℝ) else 0) := by
    intro m hm
    by_cases hs : ∃ p ∈ active L k B, p ^ 2 ∣ m
    · obtain ⟨p, hp, hp2⟩ := hs
      have hcharge : 0 ≤ ∑ q ∈ active L k B, if q ∣ m then wt L q else 0 := by
        apply sum_nonneg
        intro q hq
        split_ifs
        · exact wt_nonneg_of_mem_active hden hq
        · exact le_rfl
      have hone : (1 : ℝ) ≤ ∑ q ∈ active L k B, if q ^ 2 ∣ m then (1 : ℝ) else 0 := by
        calc
          (1 : ℝ) = (if p ^ 2 ∣ m then (1 : ℝ) else 0) := (ite_eq_left hp2).symm
          _ ≤ _ := single_le_sum (fun q _ ↦ hsquare_nonneg m q) hp
      calc
        (1.619 : ℝ) = 1.619 * 1 := (mul_one _).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_left hone hpenalty).trans
          (le_add_of_nonneg_left hcharge)
    · have hma : a < (m : ℝ) := (Nat.floor_lt ha).mp (mem_Ioc.mp (hsubset hm)).1
      have hmpos := Nat.cast_pos.mp (ha.trans_lt hma)
      have ho : 4 ≤ Ω m := by
        by_contra! ho
        exact hnone ⟨m, hm, Nat.ne_of_gt hmpos, Nat.le_of_lt_succ ho⟩
      exact (charge_bound hden hb hsize hm hmpos (fun p hp hd ↦ hs ⟨p, hp, hd⟩) ho).trans
        (le_add_of_nonneg_right
          (mul_nonneg hpenalty (sum_nonneg fun p _ ↦ hsquare_nonneg m p)))
  have hweights :
      (∑ m ∈ rough a h k, ∑ p ∈ active L k B, if p ∣ m then wt L p else 0) =
        ∑ p ∈ active L k B, wt L p * (#{m ∈ rough a h k | p ∣ m} : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hsquares :
      (∑ m ∈ rough a h k, ∑ p ∈ active L k B, if p ^ 2 ∣ m then (1 : ℝ) else 0) ≤
        ∑ p ∈ active L k B, (#{m ∈ I | p ^ 2 ∣ m} : ℝ) := by
    calc
      _ ≤ ∑ m ∈ I, ∑ p ∈ active L k B, if p ^ 2 ∣ m then (1 : ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg hsubset (fun m _ _ ↦ sum_nonneg fun p _ ↦ hsquare_nonneg m p)
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ ↦ by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hsum := sum_le_sum hpointwise
  rw [sum_const, nsmul_eq_mul, mul_comm _ (1.619 : ℝ), sum_add_distrib, ← mul_sum, hweights] at hsum
  exact hw.not_ge (hsum.trans (_root_.add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hsquares hpenalty)))

end Nat.SquareInterval
