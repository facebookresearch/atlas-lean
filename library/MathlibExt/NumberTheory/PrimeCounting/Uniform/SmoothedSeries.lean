/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.SmoothedPerron
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smoothed Perron inversion for Dirichlet series

Integrate the absolutely convergent series on a finite vertical segment.
For nonnegative coefficients the value at the real abscissa controls the
sum of the errors in scalar inversion.
-/

open Complex LSeries MeasureTheory
open scoped LSeries.notation
noncomputable section

namespace PerronKernel

/-- For real coefficients $f(n)$ and real cutoff $x$, sum $f(n)(1-n/x)$ from $n=0$ through the
natural floor of $x$. -/
@[expose] public def firstMean (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), f n * (1 - n / x)

variable {f : ℕ → ℝ} {x c T : ℝ}

/-- For $x,c>0$, continuity of the first Riesz kernel along $c+it$ follows from
`continuous_perronKernel_integrand` by division by $c+it+1$. -/
public lemma continuous_riesz_line (hx : 0 < x) (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ riesz x (c + t * I)) := by
  simpa only [riesz, div_div] using
    (continuous_perronKernel_integrand hx hc.ne').div₀
      (g := fun t : ℝ ↦ (c : ℂ) + t * I + 1) (by fun_prop)
      (fun t ↦ Complex.ne_zero_of_re_pos (by simpa using add_pos hc zero_lt_one))

private lemma term_mul (hx : 0 < x) (hf₀ : f 0 = 0) (s : ℂ) (n : ℕ) :
    term ↗f s n * riesz x s = f n * riesz (x / n) s := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf₀]
  rw [term_of_ne_zero hn, riesz, riesz, ofReal_div,
    div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n), ofReal_natCast]
  ring

private lemma hasSum_line (hx : 0 < x) (hc : 0 < c) (hf₀ : f 0 = 0)
    (hs : LSeriesSummable ↗f c) (T : ℝ) :
    HasSum (fun n ↦ (f n : ℂ) * vertical (riesz (x / n)) c T)
      (vertical (fun s ↦ LSeries ↗f s * riesz x s) c T) := by
  let z := fun t : ℝ ↦ (c : ℂ) + t * I
  have hz (t : ℝ) : (z t).re = c := by simp [z]
  have hcont (n : ℕ) : Continuous (fun t ↦ (f n : ℂ) * riesz (x / n) (z t)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf₀, continuous_const]
    exact continuous_const.mul (continuous_riesz_line (by positivity) hc)
  unfold vertical
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n t ↦ (f n : ℂ) * riesz (x / n) (z t))
    (fun n t ↦ ‖term ↗f c n‖ * ‖riesz x (z t)‖)
    (fun n ↦ (hcont n).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro n
    filter_upwards with t _
    rw [← term_mul hx hf₀, norm_mul, norm_term_eq, norm_term_eq, hz, ofReal_re]
  · filter_upwards with t _
    exact hs.norm.mul_right _
  · simp_rw [tsum_mul_right]
    exact (continuous_const.mul (continuous_riesz_line hx hc).norm).intervalIntegrable _ _
  · filter_upwards with t _
    simp_rw [← term_mul hx hf₀]
    have h := hs.of_re_le_re (s' := z t) (by rw [hz, ofReal_re])
    exact h.hasSum.mul_right _

private lemma hasSum_mean (f : ℕ → ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (f n : ℂ) * (2 * Real.pi * (max (1 - n / x) 0 : ℝ)))
      (2 * Real.pi * (firstMean f x : ℂ)) := by
  have h : HasSum (fun n : ℕ ↦ f n * max (1 - n / x) 0) (firstMean f x) := by
    have hfin : firstMean f x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), f n * max (1 - n / x) 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hu := (Nat.le_floor_iff hx.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [max_eq_left (sub_nonneg.mpr (div_le_one_of_le₀ hu hx.le))]
    rw [hfin]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    have hu : x < n := lt_of_not_ge fun e ↦
      hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor e)))
    rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hx).mpr (by linarith))), mul_zero]
  refine ((Complex.hasSum_ofReal.mpr h).mul_left (2 * Real.pi : ℂ)).congr_fun fun n ↦ ?_
  push_cast
  ring

private lemma norm_term_real (hf : ∀ n, 0 ≤ f n) (c : ℝ) (n : ℕ) :
    ‖term ↗f c n‖ = (term ↗f c n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_of_ne_zero hn, ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg _),
    ← ofReal_div, norm_real, Real.norm_eq_abs, ofReal_re, abs_of_nonneg]
  exact div_nonneg (hf n) (by positivity)

/-- Let $f$ be nonnegative with $f(0)=0$ and let its Dirichlet series $L$ converge absolutely
at $0<c ≤ 2$. For $x>0$ and $T ≥ 4$, `smoothed_perron` bounds the difference between the
vertical integral of $L(s)x^s/(s(s+1))$ at $c$ over heights $[-T,T]$ and $2π$ times `firstMean
f x` by $12|L(c)|x^c/T$. -/
public theorem smoothed_series (hx : 0 < x) (hc : 0 < c) (hu : c ≤ 2) (hT : 4 ≤ T)
    (hf : ∀ n, 0 ≤ f n) (hf₀ : f 0 = 0) (hs : LSeriesSummable ↗f c) :
    ‖vertical (fun s ↦ LSeries ↗f s * riesz x s) c T - 2 * Real.pi * (firstMean f x : ℂ)‖ ≤
      ‖LSeries ↗f c‖ * (12 * x ^ c / T) := by
  have ht : 0 < T := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (re_le_norm (LSeries ↗f c))
    (by positivity : 0 ≤ 12 * x ^ c / T))
  refine ((hasSum_line hx hc hf₀ hs T).sub (hasSum_mean f hx)).norm_le_of_bounded
    ((Complex.hasSum_re hs.hasSum).mul_right _) ?_
  intro n
  simp only [← mul_sub, norm_mul, ← norm_term_real hf]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf₀]
  have h := smoothed_perron (show 0 < x / n by positivity) hc hu hT
  rw [one_div_div] at h
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  rw [norm_term_eq, ite_eq_right hn, ofReal_re, Real.div_rpow hx.le (Nat.cast_nonneg _)]
  ring

end PerronKernel
