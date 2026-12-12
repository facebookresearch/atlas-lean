/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyStaircase
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Tests for Farey staircases and harmonic blocks -/

open Filter MetaMathlibExt

example (x : ℝ) : fareyZoom 0 x = 0 := fareyZoom_zero x

-- The first two lower approximations of 3/4 are 0 and 1/2.
example : fareyZoom 2 (3 / 2) = 1 / 2 := by
  rw [fareyZoom_eq_sum (by decide), Finset.sum_Icc_succ_top (by decide)]
  norm_num

-- At the first admissible order, the lower approximation jumps from -1 to -1/2.
example : fareyStaircase 2 (-1 / 2) - fareyStaircase 1 (-1 / 2) = 1 / 4 := by
  rw [(fareyStaircase_sub_eq (n := 2) (by decide) _).1]
  norm_num [fareyStaircase_one]

-- At 1/3 the first two approximations vanish and the third floor is exactly one.
example : fareyStaircase 3 (1 / 3) = 1 / 9 := by
  have h₂ : fareyStaircase 2 (1 / 3) = 0 := by
    have h := (fareyStaircase_sub_eq (n := 2) (by decide) (1 / 3)).1
    norm_num [fareyStaircase_one] at h
    exact h
  have h := (fareyStaircase_sub_eq (n := 3) (by decide) (1 / 3)).2
  norm_num [h₂] at h
  linarith

-- A singleton block leaves exactly its reciprocal, including at the initial index zero.
example : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) := by
  simpa using tendsto_harmonic_block_sub_integral (a := id) (b := id) (fun _ => le_rfl) tendsto_id

-- The integral on a positive dyadic block is constant, so the block sum tends to log 2.
private theorem tendsto_dyadic_harmonic_block :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc n (2 * n), (1 / k : ℝ)) atTop (nhds (Real.log 2)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply (tendsto_harmonic_block_sub_integral (a := id) (b := fun n => 2 * n)
    (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp [integral_inv_of_pos, hn', Nat.cast_mul, ne_of_gt hn']

-- At zero there are no positive floor levels.
example : Tendsto (fun n : ℕ => fareyZoom n 0) atTop (nhds 0) := by
  simpa using tendsto_fareyZoom (x := 0) le_rfl

-- At x = 2 the top level is included, and its logarithm is zero.
example : Tendsto (fun n : ℕ => fareyZoom n 2) atTop (nhds (Real.log 2)) := by
  have h := tendsto_fareyZoom (x := 2) (by norm_num)
  have hset : Finset.Icc 1 ⌊(2 : ℝ)⌋₊ = {1, 2} := by norm_num; decide
  rw [hset] at h
  convert h using 2
  norm_num

-- Below the first step the sum of logarithmic contributions is empty.
example {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      (fareyStaircase n (x / n) - fareyStaircase (n - 1) (x / n))) atTop (nhds 0) := by
  simpa [Nat.floor_eq_zero.mpr hx₁] using tendsto_sq_mul_fareyStaircase_sub hx

-- At x = 2 the upper endpoint contributes one, even though its logarithm vanishes.
example : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
    (fareyStaircase n (2 / n) - fareyStaircase (n - 1) (2 / n))) atTop
    (nhds (2 - Real.log 2)) := by
  have h := tendsto_sq_mul_fareyStaircase_sub (x := 2) (by norm_num)
  have hset : Finset.Icc 1 ⌊(2 : ℝ)⌋₊ = {1, 2} := by norm_num; decide
  rw [hset] at h
  convert h using 2
  norm_num

-- At the origin the limit is the negative of the function value.
example {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    Tendsto (fun l : ℝ => (l⁻¹ * f 0 - f 0) / (l - 1)) (nhdsWithin 1 {1}ᶜ)
      (nhds (-f 0)) := by
  simpa using tendsto_dilation_quotient hf

-- The dilation derivative of the square function is the square function itself.
example (x : ℝ) :
    Tendsto (fun l : ℝ => (l⁻¹ * (l * x) ^ 2 - x ^ 2) / (l - 1)) (nhdsWithin 1 {1}ᶜ)
      (nhds (x ^ 2)) := by
  convert tendsto_dilation_quotient (hasDerivAt_pow 2 x) using 2
  push_cast
  ring

-- At n = 2, zooming one unit above 1/2 crosses one level in each denominator.
example : fareyZoom 2 (1 + (1 : ℝ) / 2 * 2) - fareyZoom 2 ((1 : ℝ) / 2 * 2) = 3 / 2 := by
  simp only [fareyZoom_eq_sum (n := 2) (by decide),
    Finset.sum_Icc_succ_top (a := 1) (b := 1) (by decide)]
  norm_num

open Finset in
-- At order 4m+1 only the odd denominators 2m+1, 2m+3, ..., 4m+1 cross a level.
private theorem half_shift_eq_odd_block (m : ℕ) :
    let n := 4 * m + 1
    fareyZoom n (1 + (1 : ℝ) / 2 * n) - fareyZoom n ((1 : ℝ) / 2 * n) =
      ∑ i ∈ Icc m (2 * m), (1 / (2 * (i : ℝ) + 1)) := by
  let n := 4 * m + 1
  change fareyZoom n (1 + (1 : ℝ) / 2 * n) - fareyZoom n ((1 : ℝ) / 2 * n) = _
  have hn : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by positivity
  rw [fareyZoom_eq_sum hn, fareyZoom_eq_sum hn, ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ (Icc 1 n).filter (fun k => k % 2 = 1 ∧ 2 * m + 1 ≤ k), (1 / k : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hkn⟩ := mem_Icc.mp hk
      let t := (k : ℝ) / n
      let i := k / 2
      have hbase : (k : ℝ) / n * ((1 : ℝ) / 2 * n) = (k : ℝ) / 2 := by
        field_simp
      have hshift : (k : ℝ) / n * (1 + (1 : ℝ) / 2 * n) = (k : ℝ) / 2 + t := by
        rw [mul_add, hbase, mul_one, add_comm]
      have ht₀ : 0 ≤ t := by positivity
      have ht₁ : t ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hkn)
      have hsmall : (1 : ℝ) / 2 ≤ t ↔ 2 * m + 1 ≤ k := by
        dsimp only [t]
        rw [le_div_iff₀ hn']
        constructor
        · intro h
          have h' : (2 * m : ℝ) < k := by dsimp only [n] at h; push_cast at h; linarith
          exact Nat.succ_le_of_lt (by exact_mod_cast h')
        · intro h
          have h' : ((2 * m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h
          dsimp only [n]
          push_cast at h' ⊢
          linarith
      rw [hbase, hshift, ← sub_div]
      by_cases ho : k % 2 = 1
      · have hk' : (k : ℝ) = 2 * (i : ℝ) + 1 := by exact_mod_cast (show k = 2 * i + 1 by omega)
        have he : (k : ℝ) / 2 = (i : ℝ) + 1 / 2 := by linarith
        have hb : ⌊(k : ℝ) / 2⌋ = (i : ℤ) := by
          apply Int.floor_eq_iff.mpr
          push_cast
          constructor <;> linarith
        by_cases hlarge : 2 * m + 1 ≤ k
        · have hf : ⌊(k : ℝ) / 2 + t⌋ = (i : ℤ) + 1 := by
            apply Int.floor_eq_iff.mpr
            push_cast
            have ht := hsmall.2 hlarge
            constructor <;> linarith
          simp [hb, hf, ho, hlarge]
        · have hf : ⌊(k : ℝ) / 2 + t⌋ = (i : ℤ) := by
            apply Int.floor_eq_iff.mpr
            push_cast
            have ht := lt_of_not_ge fun h => hlarge (hsmall.1 h)
            constructor <;> linarith
          simp [hb, hf, ho, hlarge]
      · have hk' : (k : ℝ) = 2 * (i : ℝ) := by exact_mod_cast (show k = 2 * i by omega)
        have hklt : k < n := by omega
        have ht : t < 1 := (div_lt_one hn').2 (by exact_mod_cast hklt)
        have hb : ⌊(k : ℝ) / 2⌋ = (i : ℤ) := by
          apply Int.floor_eq_iff.mpr
          push_cast
          constructor <;> linarith
        have hf : ⌊(k : ℝ) / 2 + t⌋ = (i : ℤ) := by
          apply Int.floor_eq_iff.mpr
          push_cast
          constructor <;> linarith
        simp [hb, hf, ho]
    _ = _ := by
      refine sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkn, ho, hl⟩ := mem_filter.mp hk
        have := (mem_Icc.mp hkn).2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk l hl hkl
        have hk' := (mem_filter.mp hk).2.1
        have hl' := (mem_filter.mp hl).2.1
        omega
      · intro i hi
        obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
        exact ⟨2 * i + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
          by omega, by omega⟩, by omega⟩
      · intro k hk
        have ho := (mem_filter.mp hk).2.1
        exact congrArg (fun t : ℝ => 1 / t) (by exact_mod_cast (show k = 2 * (k / 2) + 1 by omega))

open Finset in
-- Compare the odd block with half the dyadic block, with or without its first term.
example : Tendsto (fun m : ℕ =>
    let n := 4 * m + 1
    fareyZoom n (1 + (1 : ℝ) / 2 * n) - fareyZoom n ((1 : ℝ) / 2 * n))
    atTop (nhds (Real.log 2 / 2)) := by
  apply Tendsto.congr (fun m => (half_shift_eq_odd_block m).symm)
  have h₁ := tendsto_dyadic_harmonic_block.div_const (2 : ℝ)
  have h₂ := (tendsto_dyadic_harmonic_block.sub
    (tendsto_const_div_atTop_nhds_zero_nat (C := (1 : ℝ)))).div_const (2 : ℝ)
  rw [sub_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hshift : (∑ i ∈ Ioc m (2 * m), (1 / i : ℝ)) =
        ∑ i ∈ Ico m (2 * m), (1 / ((i : ℝ) + 1)) := by
      rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add']
      simp only [Nat.cast_add, Nat.cast_one]
    rw [← add_sum_Ioc_eq_sum_Icc (show m ≤ 2 * m by omega), add_sub_cancel_left, hshift, sum_div]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · rw [div_div, mul_comm ((i : ℝ) + 1)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · intro i hi
      exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.le⟩
    · intro i _ _
      positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    have hi' : 0 < i := hm.trans_le (mem_Icc.mp hi).1
    rw [div_div, mul_comm (i : ℝ)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

-- At this shift the second logarithm is log 1, leaving just half of log 2.
example : Tendsto (fun n : ℕ => fareyZoom n (1 + (1 : ℝ) / 2 * n) - fareyZoom n ((1 : ℝ) / 2 * n))
    atTop (nhds ((Real.log 2) / 2)) := by
  have h := tendsto_fareyZoom_sub_at_rational (x := 1) (p := 1) (q := 2)
    (by norm_num) (by decide) (by decide) (by decide)
  have hset : Finset.Icc 1 ⌊((2 : ℕ) : ℝ) * 1⌋₊ = {1, 2} := by norm_num; decide
  rw [hset, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  convert h using 2 <;> norm_num [div_eq_mul_inv, mul_comm]
