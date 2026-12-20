/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SincSampling
import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerTendstoIntegralSincPow

/-! # Tests for sampling powers of the sinc function -/

open MetaMathlibExt Real Filter Topology

-- The first power gives the sawtooth series on its open interval.
example (t : ℝ) (ht : 0 < t) (ht' : t < 2 * π) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ))
      atTop (𝓝 ((π - t) / 2)) := by
  have h := tendsto_sum_sin_pow_div_pow 1 le_rfl t (fun _ => ⟨ht, ht'⟩) (by omega) _
    (tendsto_integral_sinc_pow 1 le_rfl)
  simp only [pow_one] at h
  convert h using 2
  norm_num
  ring

-- At the interior point π the series even converges absolutely.
example : Summable (fun n : ℕ => |sin ((n + 1 : ℝ) * π) / (n + 1 : ℝ)|) := by
  have h (n : ℕ) : sin ((n + 1 : ℝ) * π) = 0 := by
    simpa using sin_nat_mul_pi (n + 1)
  simp [h]

-- Away from π two consecutive numerators dominate a fixed positive constant.
example (t : ℝ) (ht : 0 < t) (ht' : t < 2 * π) (hne : t ≠ π) :
    ¬Summable (fun n : ℕ => |sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)|) := by
  have hs : sin t ≠ 0 := by
    intro h
    apply hne
    apply sub_eq_zero.mp
    exact (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp (by rw [sin_sub_pi, h, neg_zero])
  have pair (x : ℝ) : |sin t| ≤ |sin (x + t)| + |sin x| := by
    calc
      |sin t| = |sin (x + t) * cos x - cos (x + t) * sin x| := by
        rw [← sin_sub, add_sub_cancel_left]
      _ ≤ |sin (x + t)| + |sin x| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  intro h
  have hshift := h.comp_injective (i := fun n : ℕ => n + 1) Nat.succ_injective
  have hminor : Summable (fun n : ℕ => |sin t| / ((n : ℝ) + 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hshift.add h)
    intro n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, abs_div,
      abs_of_pos (show 0 < (n : ℝ) + 1 by positivity),
      abs_of_pos (show 0 < (n : ℝ) + 1 + 1 by positivity)]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    have hp := pair (((n : ℝ) + 1) * t)
    rw [show ((n : ℝ) + 1) * t + t = (n + 2) * t by ring] at hp
    refine (div_le_div_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ n + 2)).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith))
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 2]
  refine (hminor.div_const |sin t|).congr fun n => ?_
  push_cast
  field_simp [abs_ne_zero.mpr hs]

-- Zero spacing is included for the second power.
example : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
    sin ((n + 1 : ℝ) * 0) ^ 2 / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  convert tendsto_sum_sin_pow_div_pow 2 (by decide) 0 (by omega)
    (fun _ => ⟨le_rfl, by positivity⟩) _ (tendsto_integral_sinc_pow 2 (by decide)) using 2
  norm_num

-- The upper endpoint need not give the zero series.
example : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
    sin ((n + 1 : ℝ) * (2 * π / 3)) ^ 3 / (n + 1 : ℝ) ^ 3) atTop (𝓝 (π ^ 3 / 54)) := by
  convert tendsto_sum_sin_pow_div_pow 3 (by decide) (2 * π / 3) (by omega)
    (fun _ => ⟨by positivity, by norm_num⟩) _ (tendsto_integral_sinc_pow 3 (by decide)) using 2
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]
  ring
