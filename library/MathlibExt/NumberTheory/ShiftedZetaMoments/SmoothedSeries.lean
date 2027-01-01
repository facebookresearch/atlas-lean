/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.SquaredKernel
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smoothed L-series on a truncated vertical line

Suppose an L-series is absolutely convergent at `s + 2`. Integrating its translate against
`exp(l w) / w²` up to height `R ≥ 2` on the line of real part two yields a finite sum with
weights `l - log n` for `1 ≤ n ≤ exp l`, multiplied by `2π`. The error is at most
`6 exp(2l) / R` times the sum of absolute values at `s + 2`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex MeasureTheory

/-- The L-series at `s`, cut off at `exp l` with weights `l - log n`. -/
noncomputable def smoothedSum (a : ℕ → ℂ) (s : ℂ) (l : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp l⌋₊, LSeries.term a s n * ((l - Real.log n : ℝ) : ℂ)

variable {a : ℕ → ℂ} {s : ℂ} {R : ℝ}

/-- Translating an L-series term by `w` shifts the exponential parameter by `-log n`.
For `n = 0` both terms vanish by the definition of `LSeries.term`. -/
theorem term_mul_exp (a : ℕ → ℂ) (s w : ℂ) (l : ℝ) (n : ℕ) :
    LSeries.term a (s + w) n * exp (l * w) =
      LSeries.term a s n * exp (((l - Real.log n : ℝ) : ℂ) * w) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _ hn',
    ofReal_sub, ofReal_log (by positivity), ofReal_natCast, sub_mul, exp_sub,
    ← cpow_def_of_ne_zero hn']
  ring

/-- If the L-series of `a` converges absolutely at `s + 2`, the translated series times the
exponential can be integrated termwise with the squared denominator along the vertical segment
from `2 - i R` to `2 + i R`, for any real `l` and `R`. -/
theorem hasSum_vertical_LSeries (ha : LSeriesSummable a (s + 2)) (l R : ℝ) :
    HasSum (fun n => LSeries.term a s n *
        vertical R 2 (fun w => exp (((l - Real.log n : ℝ) : ℂ) * w)))
      (vertical R 2 (fun w => LSeries a (s + w) * exp (l * w))) := by
  let w := fun t : ℝ => (2 : ℂ) + t * I
  let F := fun (n : ℕ) (t : ℝ) =>
    LSeries.term a s n * exp (((l - Real.log n : ℝ) : ℂ) * w t) * (w t ^ 2)⁻¹
  have hw (t) : 1 ≤ ‖w t‖ := le_trans (by norm_num [w]) (re_le_norm _)
  have hn (t) : w t ^ 2 ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (hw t)))
  have hF (n) : Continuous (F n) := by
    have hw' : Continuous w := by unfold w; fun_prop
    unfold F
    fun_prop
  have h (t : ℝ) : HasSum (fun n => F n t)
      (LSeries a (s + w t) * exp (l * w t) * (w t ^ 2)⁻¹) := by
    have h' : LSeriesSummable a (s + w t) := ha.of_re_le_re (by simp [w])
    have hs' : HasSum (LSeries.term a (s + w t)) (LSeries a (s + w t)) := h'.LSeriesHasSum
    refine ((hs'.mul_right (exp (l * w t))).mul_right _).congr_fun fun n => ?_
    simp only [F, term_mul_exp]
  have hb (n t) : ‖F n t‖ ≤ ‖LSeries.term a (s + 2) n‖ * Real.exp (2 * l) := by
    have hn' : ‖LSeries.term a (s + w t) n‖ = ‖LSeries.term a (s + 2) n‖ := by
      simp [LSeries.norm_term_eq, w]
    have he : ‖exp (l * w t)‖ = Real.exp (2 * l) := by simp [norm_exp, w, mul_comm]
    simp only [F, ← term_mul_exp, norm_mul, hn', he, norm_inv, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (hw t)))
  have hsum : Summable fun n => ‖LSeries.term a (s + 2) n‖ * Real.exp (2 * l) :=
    (summable_norm_iff.mpr ha).mul_right _
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -R) (b := R) (F := F) (fun n _ => ‖LSeries.term a (s + 2) n‖ * Real.exp (2 * l))
    (fun n => (hF n).aestronglyMeasurable) (fun n => ae_of_all _ fun t _ => hb n t)
    (ae_of_all _ fun _ _ => hsum) intervalIntegrable_const
    (f := fun t => LSeries a (s + w t) * exp (l * w t) * (w t ^ 2)⁻¹)
    (ae_of_all _ fun t _ => h t)
  refine hi.congr_fun fun n => ?_
  simp only [F, vertical, w, ofReal_ofNat, mul_assoc, intervalIntegral.integral_const_mul]

/-- If the L-series of `a` converges absolutely at `s + 2` and `R ≥ 2`, the integral with
exponential parameter `l` at height `R` differs from `2π` times the smoothed sum by at most
`6 exp(2l) / R` times the sum of absolute values at `s + 2`. -/
theorem vertical_LSeries_bound (ha : LSeriesSummable a (s + 2)) (l : ℝ) (hR : 2 ≤ R) :
    ‖vertical R 2 (fun w => LSeries a (s + w) * exp (l * w)) -
      2 * Real.pi * smoothedSum a s l‖ ≤
        6 * Real.exp (2 * l) / R * ∑' n, ‖LSeries.term a (s + 2) n‖ := by
  let u := fun n : ℕ => l - Real.log n
  have hsum : HasSum (fun n => LSeries.term a s n * (2 * Real.pi * (max (u n) 0 : ℝ)))
      (2 * Real.pi * smoothedSum a s l) := by
    let S := Finset.Icc 1 ⌊Real.exp l⌋₊
    have hzero (n) (hn : n ∉ S) :
        LSeries.term a s n * (2 * Real.pi * (max (u n) 0 : ℝ)) = 0 := by
      by_cases h : n = 0
      · simp [h]
      have hp : 0 < (n : ℝ) := by positivity
      have hl : Real.exp l < n := Nat.lt_of_floor_lt (by
        simp only [S, Finset.mem_Icc] at hn
        omega)
      have hu : u n ≤ 0 := sub_nonpos.mpr ((Real.lt_log_iff_exp_lt hp).mpr hl).le
      simp [max_eq_right hu]
    have e : 2 * Real.pi * smoothedSum a s l =
        ∑ n ∈ S, LSeries.term a s n * (2 * Real.pi * (max (u n) 0 : ℝ)) := by
      rw [smoothedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hu : 0 ≤ u n := sub_nonneg.mpr ((Real.log_le_iff_le_exp hp).mpr
        ((Nat.le_floor_iff (Real.exp_pos l).le).mp (Finset.mem_Icc.mp hn).2))
      rw [max_eq_left hu]
      unfold u
      ring
    rw [e]
    exact hasSum_sum_of_ne_finset_zero hzero
  refine ((hasSum_vertical_LSeries ha l R).sub hsum).norm_le_of_bounded
    ((summable_norm_iff.mpr ha).hasSum.mul_left _) fun n => ?_
  simp only [← mul_sub]
  have he : ‖LSeries.term a (s + 2) n‖ * Real.exp (2 * l) =
      ‖LSeries.term a s n‖ * Real.exp (2 * u n) := by
    have hE (t : ℝ) : ‖exp ((t : ℂ) * 2)‖ = Real.exp (2 * t) := by simp [norm_exp, mul_comm]
    simpa only [norm_mul, hE, u] using congrArg norm (term_mul_exp a s 2 l n)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (squared_kernel hR (u n)) (norm_nonneg _)).trans_eq ?_
  calc
    _ = 6 / R * (‖LSeries.term a s n‖ * Real.exp (2 * u n)) := by ring
    _ = _ := by rw [← he]; ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
