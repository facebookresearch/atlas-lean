/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A right endpoint sum for a Gaussian moment

For a positive cutoff `T`, compare the function `t² exp(-0.37 t²)`
at each right endpoint of a uniform grid with its integral over the
preceding interval. Only the increasing factor `t²` contributes to the
overshoot. We integrate by parts on the finite interval and use the
Gaussian integral on the positive half-line.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open MeasureTheory Set Filter Real

/-- The second moment integrand for the unnormalized Gaussian
with exponent `-0.37 t²`. -/
def moment (t : ℝ) : ℝ := t ^ 2 * exp (-(37 / 100) * t ^ 2)

/-- The moment integrand is nonnegative since the exponential is positive. -/
theorem moment_nonneg (t : ℝ) : 0 ≤ moment t := by unfold moment; positivity

private theorem integral_moment {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, moment t) ≤ 11 / 5 := by
  let g (t : ℝ) := exp (-(37 / 100) * t ^ 2)
  have hd (t : ℝ) : HasDerivAt (fun x => x * g x) (g t - 74 / 100 * moment t) t := by
    have h := (hasDerivAt_id' t).mul
      ((((hasDerivAt_id' t).pow 2).const_mul (-(37 / 100 : ℝ))).exp)
    convert h using 1
    unfold g moment
    norm_num
    ring
  have hg : Continuous g := by unfold g; fun_prop
  have hm : Continuous moment := by unfold moment; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (fun x _ => hd x)
    ((hg.sub (continuous_const.mul hm)).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    (g := fun t => 74 / 100 * moment t) ((continuous_const.mul hm).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, zero_mul, sub_zero] at hi
  have hg' : (∫ t in (0 : ℝ)..T, g t) ≤ 3 / 2 := by
    rw [intervalIntegral.integral_of_le ht]
    have hj : Integrable g := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 37 / 100)
    refine (setIntegral_mono_set (s := Ioc 0 T) (t := Ioi 0) hj.integrableOn
      (Eventually.of_forall fun t => (exp_pos _).le) (Eventually.of_forall fun _ h => h.1)).trans ?_
    unfold g
    rw [integral_gaussian_Ioi]
    have hs : √(π / (37 / 100)) ≤ 3 :=
      sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d2]⟩
    linarith
  have hp : 0 ≤ T * g T := mul_nonneg ht (exp_pos _).le
  linarith

private theorem step_moment {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (b - a) * moment b ≤ (∫ t in a..b, moment t) + 2 * T * (b - a) ^ 2 := by
  have hm : Continuous moment := by unfold moment; fun_prop
  have h (t) (ht : t ∈ Icc a b) : moment b - 2 * T * (b - a) ≤ moment t := by
    have hs := pow_le_pow_left₀ (ha.trans ht.1) ht.2 2
    have hc : exp (-(37 / 100) * b ^ 2) ≤ exp (-(37 / 100) * t ^ 2) :=
      exp_le_exp.mpr (by linarith)
    have hi : b ^ 2 - t ^ 2 ≤ 2 * T * (b - a) := by
      rw [sq_sub_sq, mul_comm (b + t), mul_comm (2 * T)]
      exact mul_le_mul (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
    have he : exp (-(37 / 100) * b ^ 2) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [sq_nonneg b])
    unfold moment
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg t),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs)]
  have hd := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hm.intervalIntegrable _ _ (μ := volume)) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at hd
  linarith

/-- On the uniform grid of positive order `N` with cutoff `T > 0`,
the sum of the moment integrand at the interior nodes, times `T`,
is at most `(11/5)N + 2T³`. This uses `integral_gaussian_Ioi` and
`intervalIntegral.sum_integral_adjacent_intervals`. -/
theorem grid_moment {T : ℝ} (ht : 0 < T) {N : ℕ} (hn : 0 < N) :
    T * (∑ k ∈ Finset.Ico 1 N, moment (T * (k / (N : ℝ)))) ≤
      11 / 5 * N + 2 * T ^ 3 := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let a (i : ℕ) := T * (i / (N : ℝ))
  have he (i : ℕ) : a (i + 1) - a i = T / N := by
    unfold a
    push_cast
    ring
  have hb (i : ℕ) (hi : i ∈ Finset.range N) :
      T / N * moment (a (i + 1)) ≤ (∫ t in a i..a (i + 1), moment t) +
        2 * T * (T / N) ^ 2 := by
    have h : a (i + 1) ≤ T := by
      exact mul_le_of_le_one_right ht.le ((div_le_one hn').mpr
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    have h' : a i ≤ a (i + 1) := sub_nonneg.mp (by rw [he]; positivity)
    simpa only [he] using step_moment (by unfold a; positivity : 0 ≤ a i) h' h
  have hs := Finset.sum_le_sum hb
  have hm : Continuous moment := by unfold moment; fun_prop
  rw [← Finset.mul_sum, Finset.sum_add_distrib, intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => hm.intervalIntegrable (a i) (a (i + 1))), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, show a 0 = 0 by simp [a], show a N = T by simp [a, hn'.ne']] at hs
  have hl : (∑ k ∈ Finset.Ico 1 N, moment (a k)) ≤
      ∑ i ∈ Finset.range N, moment (a (i + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_comm 1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => moment_nonneg _
  refine (mul_le_mul_of_nonneg_left hl ht.le).trans ?_
  have hu := hs.trans (add_le_add_left (integral_moment ht.le) _)
  have hv := mul_le_mul_of_nonneg_left hu hn'.le
  field_simp at hv
  linarith

end BerryEsseen.VanBeek
