/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper prime powers in a smoothed Chebyshev sum

For `n ≥ 1316`, with `δ = 155 log (1 + 1 / n) / 2`, the sum of `Λ(m)` weighted by the triangle
weight `splineWeight δ 1 (log m - log n ^ 155)`, over the integers `m` that are not prime, is at
most `n ^ 155 (e ^ δ - 1) ^ 2 / 8` (`prime_power_part_bound`).
-/

namespace MetaMathlibExt

open Real Chebyshev

private lemma nonprime_spline_sum_le {x y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ)
    (he : log x + 2 * δ = log y) :
    ∑' m : ℕ, (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
        splineWeight δ 1 (log m - log x) ≤ (psi y - theta y) * δ := by
  let S := (Finset.Ioc 0 ⌊y⌋₊).filter (fun m => ¬m.Prime)
  have hsupp (m : ℕ) (hm : m ∉ S) :
      (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
        splineWeight δ 1 (log m - log x) = 0 := by
    by_cases hp : m.Prime
    · simp [hp]
    rw [ite_eq_right hp]
    by_contra h
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hs : log m - log x ∈ Set.Icc 0 ((((1 : ℕ) : ℝ) + 1) * δ) := by
      by_contra hh
      exact right_ne_zero_of_mul h (splineWeight_eq_zero hδ.le 1 hh)
    have hv := hs.2
    norm_num at hv
    have hmy : (m : ℝ) ≤ y := (log_le_log_iff (Nat.cast_pos.mpr hm0) hy).mp (by linarith)
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm0, Nat.le_floor hmy⟩, hp⟩)
  rw [tsum_eq_sum hsupp, psi_sub_theta_eq_sum_not_prime, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [ite_eq_right (Finset.mem_filter.mp hm).2]
  have hw := splineWeight_le hδ.le 1 (log m - log x)
  rw [pow_one] at hw
  exact mul_le_mul_of_nonneg_left hw ArithmeticFunction.vonMangoldt_nonneg

private lemma proper_power_chebyshev_bound {a : ℝ} (ha : 4 ≤ a) :
    psi ((a + 1) ^ 155) - theta ((a + 1) ^ 155) ≤ 1 / 8 * a ^ 154 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a + 1 := by linarith
  have hs : sqrt ((a + 1) ^ 155) ≤ (2 * a) ^ 78 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact (pow_le_pow_right₀ ha1 (by decide : 155 ≤ 78 * 2)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hl : log ((a + 1) ^ 155) ≤ 155 * a := by
    rw [log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < a + 1)]
  have hc : 310 * 2 ^ 78 ≤ 1 / 8 * a ^ 75 := by
    calc
      _ ≤ 1 / 8 * (4 : ℝ) ^ 75 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ _ := psi_sub_theta_le (one_le_pow₀ ha1)
    _ ≤ 2 * (2 * a) ^ 78 * (155 * a) := by
      have := log_nonneg (one_le_pow₀ (n := 155) ha1)
      gcongr
    _ = 310 * 2 ^ 78 * a ^ 79 := by ring
    _ ≤ (1 / 8 * a ^ 75) * a ^ 79 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private lemma triangle_width_lower {a : ℝ} (ha : 1 ≤ a) :
    1 / a ≤ 155 * log (1 + 1 / a) / 2 := by
  have ha0 : 0 < a := by linarith
  have h := one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1 / a)
  rw [show 1 - (1 + 1 / a)⁻¹ = 1 / (a + 1) by field_simp; ring] at h
  have h' : 1 / a ≤ 2 * (1 / (a + 1)) := by
    field_simp
    linarith
  linarith [one_div_pos.mpr (by positivity : 0 < a + 1)]

private lemma triangle_upper_log {a : ℝ} (ha : 0 < a) :
    log (a ^ 155) + 2 * (155 * log (1 + 1 / a) / 2) = log ((a + 1) ^ 155) := by
  have he : a + 1 = a * (1 + 1 / a) := by field_simp
  rw [log_pow, log_pow, he, log_mul ha.ne' (by positivity)]
  push_cast
  ring

private lemma triangle_main_lower {a δ : ℝ} (ha : 0 < a) (hδ : 1 / a ≤ δ) :
    a ^ 154 * δ ≤ a ^ 155 * (exp δ - 1) ^ 2 := by
  have hδ0 := (one_div_pos.mpr ha).trans_le hδ
  have h1 : 1 ≤ a * δ := by rw [div_le_iff₀ ha, mul_comm] at hδ; exact hδ
  have h2 : δ ≤ exp δ - 1 := by linarith only [add_one_le_exp δ]
  calc
    _ ≤ a ^ 154 * (a * δ * δ) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ0.le h1) (by positivity)
    _ = a ^ 155 * δ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Let `n ≥ 1316`, `x = n ^ 155` and `δ = 155 log (1 + 1/n) / 2`. The nonprime terms
of the von Mangoldt sum with weight `splineWeight δ 1 (log m - log x)` contribute at most
`x (exp δ - 1) ^ 2 / 8`. -/
public theorem prime_power_part_bound {n : ℕ} (hn : 1316 ≤ n) :
    ∑' m : ℕ, (if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) *
        splineWeight (155 * Real.log (1 + 1 / (n : ℝ)) / 2) 1
          (Real.log m - Real.log ((n : ℝ) ^ 155)) ≤
      1 / 8 * ((n : ℝ) ^ 155 * (Real.exp (155 * Real.log (1 + 1 / (n : ℝ)) / 2) - 1) ^ 2) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hδ := triangle_width_lower (a := n) (by linarith)
  have hδ0 := (one_div_pos.mpr hn0).trans_le hδ
  refine (nonprime_spline_sum_le (by positivity) hδ0 (triangle_upper_log hn0)).trans ?_
  refine (mul_le_mul_of_nonneg_right (proper_power_chebyshev_bound hn4) hδ0.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (triangle_main_lower hn0 hδ) (by norm_num)

end MetaMathlibExt
