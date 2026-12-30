/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.KAM

/-!
# An invariant curve for cosine forcing at rotation number `√2`
-/

namespace MathlibExtTest.Dynamics.KAM

open MathlibExt.Dynamics.KAMWanted.Dynamics
open scoped ContDiff

private lemma one_le_abs_cast {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  rcases lt_or_gt_of_ne hz with hn | hp
  · rw [abs_of_neg (by exact_mod_cast hn)]
    exact_mod_cast (by omega : (1 : ℤ) ≤ -z)
  · rw [abs_of_pos (by exact_mod_cast hp)]
    exact_mod_cast (by omega : (1 : ℤ) ≤ z)

private lemma sqrt_two_diophantine : IsDiophantine (Real.sqrt 2) := by
  refine ⟨1 / 5, by norm_num, fun p q hq ↦ ?_⟩
  let x : ℝ := (p : ℝ) / (q : ℝ)
  let a : ℝ := Real.sqrt 2
  have ha : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a ≤ 2 := by nlinarith
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hqSq : 1 ≤ (q : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [one_le_abs_cast hq, sq_nonneg (|(q : ℝ)| - 1)]
  change (1 / 5) / (q : ℝ) ^ 2 ≤ |a - x|
  by_cases hnear : |a - x| ≤ 1
  · let k : ℤ := p ^ 2 - 2 * q ^ 2
    have hkR : (k : ℝ) = (x ^ 2 - 2) * (q : ℝ) ^ 2 := by
      dsimp [k, x]
      push_cast
      field_simp
    have hne : x ^ 2 - 2 ≠ 0 := by
      intro hzero
      have hprod : (x - a) * (x + a) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · exact irrational_sqrt_two.ne_rational p q (by linarith)
      · have he : a = ((-p : ℤ) : ℝ) / q := by
          push_cast
          rw [neg_div]
          change a = -x
          linarith
        exact irrational_sqrt_two.ne_rational (-p) q he
    have hk : k ≠ 0 := by
      intro hk
      have h := mul_ne_zero hne (pow_ne_zero 2 hqR)
      rw [hk, Int.cast_zero] at hkR
      exact h hkR.symm
    have hnorm : |(k : ℝ)| = |a - x| * |x + a| * (q : ℝ) ^ 2 := by
      rw [hkR, abs_mul, abs_of_nonneg (sq_nonneg (q : ℝ)),
        show x ^ 2 - 2 = (x - a) * (x + a) by nlinarith, abs_mul, abs_sub_comm x a]
    have hsum : |x + a| ≤ 5 := calc
      |x + a| = |(x - a) + 2 * a| := by ring_nf
      _ ≤ |x - a| + |2 * a| := abs_add_le _ _
      _ ≤ 5 := by
        rw [abs_sub_comm x a, abs_of_nonneg (mul_nonneg (by norm_num) ha₀)]
        linarith
    have hbound := (one_le_abs_cast hk).trans <| hnorm.le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) (sq_nonneg _))
    apply (div_le_iff₀ (sq_pos_of_ne_zero hqR)).2
    linarith only [hbound, show |a - x| * 5 * (q : ℝ) ^ 2 =
      5 * (|a - x| * (q : ℝ) ^ 2) by ring]
  · exact (div_le_one (by positivity)).2 (by linarith) |>.trans (le_of_lt (lt_of_not_ge hnear))

example : ∃ c : ℝ, 0 < c ∧ ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ StrictMono q ∧
    Function.Periodic (fun t ↦ q t - t) 1 ∧
    (∀ t : ℝ, q (t + Real.sqrt 2) - 2 * q t + q (t - Real.sqrt 2) =
      c * Real.cos (2 * Real.pi * q t)) ∧ ∃ t : ℝ, q t ≠ t := by
  let f (x : ℝ) := Real.cos (2 * Real.pi * x)
  have hfa : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    exact AnalyticAt.comp (f := fun t : ℝ ↦ 2 * Real.pi * t) Real.analyticAt_cos
      (analyticAt_const.mul analyticAt_id)
  have hfp : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hfn : ¬ ∃ k : ℝ, ∀ x, f x = k := by
    rintro ⟨k, hk⟩
    have h₀ := hk 0
    have h₁ := hk (1 / 2)
    have hπ : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    simp only [f, mul_zero, Real.cos_zero] at h₀
    change Real.cos (2 * Real.pi * (1 / 2)) = k at h₁
    rw [hπ, Real.cos_pi] at h₁
    linarith
  have hfm : (∫ x in (0 : ℝ)..1, f x) = 0 := by
    have hπ : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hd (x : ℝ) : HasDerivAt (fun y ↦ Real.sin (2 * Real.pi * y) / (2 * Real.pi)) (f x) x := by
      have h := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
        ((hasDerivAt_id' x).const_mul (2 * Real.pi))).div_const (2 * Real.pi)
      simpa [f, Function.comp_def, mul_div_cancel_right₀ _ hπ] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  obtain ⟨c₀, hc₀, h⟩ := kam_invariant_curve (Real.sqrt 2) sqrt_two_diophantine f hfa hfp hfn hfm
  have hc : 0 < c₀ / 2 := half_pos hc₀
  obtain ⟨q, hq, hmono, hper, heq⟩ := h (c₀ / 2) (by rw [abs_of_pos hc]; exact half_lt_self hc₀)
  refine ⟨c₀ / 2, hc, q, hq, hmono, hper, heq, ?_⟩
  by_contra! hid
  have hzero := heq 0
  simp only [hid, f, zero_add, zero_sub, mul_zero, sub_zero, Real.cos_zero, mul_one] at hzero
  linarith

end MathlibExtTest.Dynamics.KAM
