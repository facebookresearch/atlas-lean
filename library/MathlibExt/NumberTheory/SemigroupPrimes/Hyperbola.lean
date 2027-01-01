/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Rectangles
public import MathlibExt.NumberTheory.SemigroupPrimes.RoughBox
import Mathlib.Tactic.FieldSimp

/-!
# Bilinear sums with a product cutoff

For `T > 0`, `1 ≤ log T`, and `0 < η ≤ 1`, the number of rectangles is at most
`(1 / log (1 + η) + 1) * log T`. For a primitive additive character of positive
modulus `q`, with `z ≥ 32` and `q * exp z ≤ T`, the error from excess pairs is
bounded using the rough numbers in the single interval `(T, (1 + η) * T]`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real ArithmeticFunction

variable {q : ℕ} [NeZero q] {ψ : AddChar (ZMod q) ℂ} {z T η : ℝ}

private theorem log_range (hT : 0 < T) (hl : 1 ≤ log T) (hη : η ≤ 1)
    {n : ℕ} (hn : 0 < n) (he : (n : ℝ) ≤ (1 + η) * T) : Real.log n ≤ 2 * log T := by
  have h : (n : ℝ) ≤ 2 * T := he.trans (mul_le_mul_of_nonneg_right (by linarith) hT.le)
  have he' := log_le_log (by positivity) h
  rw [log_mul (by norm_num) hT.ne'] at he'
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem rectangle_bound (hψ : ψ.IsPrimitive) (hz : 32 ≤ z) (hT : 0 < T)
    (hl : 1 ≤ log T) (hq : q * exp z ≤ T) (hη : 0 < η) (hη' : η ≤ 1)
    {j : ℕ} (hj : j ∈ indices z T η) :
    ‖∑ x ∈ rectangle z T η j, pairWeight (fun n => ψ n) x‖ ≤
      (2 * log T) * (2 * T) / z ^ 2 * boxLoss z q := by
  have he := side_product z T hη j
  have hm := (mem_filter.mp hj).2
  have hp := left_lower z hη (j + 1)
  have hq' : q * exp z ≤ left z η (j + 1) * (T / left z η j) := by
    rw [he]
    exact hq.trans (le_mul_of_one_le_left hT.le (by linarith))
  have hL : 0 ≤ 2 * log T := by linarith
  have hf (n) (hn : n ∈ firstSide z η j) : ‖(Λ n : ℂ)‖ ≤ 2 * log T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    obtain ⟨⟨⟨hn', hu⟩, _⟩, _⟩ := mem_firstSide.mp hn
    refine vonMangoldt_le_log.trans (log_range hT hl hη' hn' (hu.trans ?_))
    rw [← he]
    exact le_mul_of_one_le_right (left_pos _ _ _).le
      ((one_le_exp_iff.mpr (by linarith)).trans hm)
  rw [rectangle, sum_product]
  simp only [pairWeight, ← mul_sum]
  refine (rough_box hψ hz hp hm hq' (filter_subset _ _) (filter_subset (1 < ·) _)
    hL hf).trans ?_
  rw [he]
  have := boxLoss_nonneg z q
  have : 0 < log T := by linarith
  gcongr
  linarith

private theorem cover_bound (hψ : ψ.IsPrimitive) (hz : 32 ≤ z) (hT : 0 < T)
    (hl : 1 ≤ log T) (hq : q * exp z ≤ T) (hη : 0 < η) (hη' : η ≤ 1) :
    ‖∑ x ∈ cover z T η, pairWeight (fun n => ψ n) x‖ ≤
      T * (4 * (1 / log (1 + η) + 1) * (log T / z) ^ 2 * boxLoss z q) := by
  have hl' : 0 < log T := by linarith
  have hu : 0 < log (1 + η) := log_pos (by linarith)
  have hc : ((indices z T η).card : ℝ) ≤ (1 / log (1 + η) + 1) * log T := by
    have h : (indices z T η).card ≤ ⌈log T / log (1 + η)⌉₊ := by
      unfold indices
      exact (card_filter_le _ _).trans_eq (card_range _)
    refine (Nat.cast_le.mpr h).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add le_rfl hl
  rw [cover, sum_biUnion (fun _ _ _ _ h => rectangle_disjoint z T hη h)]
  refine (norm_sum_le_of_le _ (fun _ hj => rectangle_bound hψ hz hT hl hq hη hη' hj)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have := boxLoss_nonneg z q
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

private theorem shell_bound (hz : 32 ≤ z) (hT : 0 < T) (hη : 0 < η) :
    ((shell z T η).card : ℝ) ≤
      η * T * (countConstant / z) + (countConstant + 2) * exp (4 * z) := by
  have he := le_mul_of_one_le_left hT.le (show 1 ≤ 1 + η by linarith)
  have hc := countConstant_pos
  have hz' : 0 < z := by linarith
  have hu : (⌊(1 + η) * T⌋₊ : ℝ) - ⌊T⌋₊ ≤ η * T + 1 := by
    linarith [Nat.floor_le (hT.le.trans he), Nat.lt_floor_add_one T]
  have hm : countConstant / z ≤ countConstant * exp (4 * z) :=
    (div_le_self hc.le (by linarith)).trans
      (le_mul_of_one_le_right hc.le (one_le_exp_iff.mpr (by positivity)))
  refine (sifted_interval (by linarith : 2 ≤ z) (Nat.floor_mono he)).trans ?_
  linarith only [hm, mul_le_mul_of_nonneg_right hu (show 0 ≤ countConstant / z by positivity)]

/-- For a positive modulus `q` and primitive character `ψ`, bound the sum
over pairs of integers greater than one with product at most `T` and no
prime factor at most `exp z`, weighted by von Mangoldt on the first factor.
Assume `z ≥ 32`, `T > 0`, `log T ≥ 1`, `q * exp z ≤ T`, and `0 < η ≤ 1`. -/
theorem pairs_bound (hψ : ψ.IsPrimitive) (hz : 32 ≤ z) (hT : 0 < T) (hl : 1 ≤ log T)
    (hq : q * exp z ≤ T) (hη : 0 < η) (hη' : η ≤ 1) :
    ‖∑ x ∈ pairs z T, pairWeight (fun n => ψ n) x‖ ≤
      T * (4 * (1 / log (1 + η) + 1) * (log T / z) ^ 2 * boxLoss z q) +
        (η * T * (countConstant / z) + (countConstant + 2) * exp (4 * z)) * (2 * log T) := by
  have hz' : 0 ≤ z := by linarith
  have hs (n) (hn : n ∈ shell z T η) : 0 < n ∧ Real.log n ≤ 2 * log T := by
    obtain ⟨ha, hb⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have hn' : 0 < n := by omega
    exact ⟨hn', log_range hT hl hη' hn' ((Nat.le_floor_iff (by positivity)).mp hb)⟩
  have he := factor_mass hs (excess_subset hz' hT hη)
    (f := fun n => ψ n) (fun n => (AddChar.norm_apply _ _).le)
  have ha := sum_sdiff (f := pairWeight (fun n => ψ n)) (pairs_subset hz' hT hη)
  rw [← sub_eq_iff_eq_add'.mpr ha.symm]
  exact (norm_sub_le _ _).trans (add_le_add (cover_bound hψ hz hT hl hq hη hη')
    (he.trans (mul_le_mul_of_nonneg_right (shell_bound hz hT hη) (by linarith))))

end MetaMathlibExt.SemigroupPrimes
