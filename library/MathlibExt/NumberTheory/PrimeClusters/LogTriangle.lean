/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.MellinTransform
import MathlibExt.Analysis.MellinInversePowerOfLinear
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import Mathlib.Tactic

/-!
# A logarithmic triangle for weighted prime counts

The second difference of a logarithmic weight localizes a sum to a multiplicative interval.
Each of the three sums is an inverse Mellin transform with an absolutely integrable kernel.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset MeasureTheory Real Chebyshev MetaMathlibExt MellinInversePowerOfLinear
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

/-- Positive part of `log Y - log n` for positive `n`, with zero weight at zero. -/
@[expose] public noncomputable def logWeight (Y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else max 0 (log Y - log n)

/-- The second difference of `logWeight` at scales `X`, `X/2`, and `X/4`. -/
@[expose] public noncomputable def triangle (X : ℝ) (n : ℕ) : ℝ :=
  logWeight X n - 2 * logWeight (X / 2) n + logWeight (X / 4) n

private lemma triangle_formula {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) :
    triangle X n = max 0 (min (log X - log n) (log 4 - (log X - log n))) := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
  simp only [triangle, logWeight, ite_eq_right hn, log_div hX.ne' (by norm_num : (2 : ℝ) ≠ 0),
    log_div hX.ne' (by norm_num : (4 : ℝ) ≠ 0), h4, max_def, min_def]
  have := log_pos (show (1 : ℝ) < 2 by norm_num)
  split_ifs <;> linarith

/-- At positive scale the triangle is nonnegative and at most one. -/
public lemma triangle_bounds {X : ℝ} (hX : 0 < X) (n : ℕ) :
    0 ≤ triangle X n ∧ triangle X n ≤ 1 := by
  by_cases hn : n = 0
  · simp [triangle, logWeight, hn]
  rw [triangle_formula hX hn]
  refine ⟨le_max_left .., max_le zero_le_one ?_⟩
  have ht := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  apply min_le_iff.mpr
  by_cases h : log X - log n ≤ 1
  · exact Or.inl h
  exact Or.inr (by linarith)

/-- For `X > 0`, the triangle weight vanishes whenever `n ≤ X/4` or `X ≤ n`. -/
public lemma triangle_eq_zero {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : (n : ℝ) ≤ X / 4 ∨ X ≤ n) :
    triangle X n = 0 := by
  by_cases hn0 : n = 0
  · simp [triangle, logWeight, hn0]
  have hn' : (0 : ℝ) < n := by positivity
  rw [triangle_formula hX hn0, max_eq_left_iff, min_le_iff]
  rcases hn with h | h
  · have hlog := log_le_log hn' h
    rw [log_div hX.ne' (by norm_num)] at hlog
    exact Or.inr (by linarith)
  exact Or.inl (sub_nonpos.mpr (log_le_log hX h))

private lemma triangle_middle {X : ℝ} (hX : 0 < X) {n : ℕ}
    (h₁ : 3 * X / 8 < n) (h₂ : (n : ℝ) ≤ 3 * X / 4) : 1 / 4 ≤ triangle X n := by
  have hn : (0 : ℝ) < n := by linarith
  have hlo := log_le_log (show (0 : ℝ) < 3 * X / 8 by positivity) h₁.le
  have hhi := log_le_log hn h₂
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have h' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at h h'
  rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) hX.ne',
    show (8 : ℝ) = 4 * 2 by norm_num, log_mul (by norm_num) (by norm_num)] at hlo
  rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) hX.ne'] at hhi
  rw [triangle_formula hX (by exact_mod_cast hn.ne')]
  exact le_max_of_le_right (le_min (by norm_num at h; linarith) (by norm_num at h'; linarith))

/-- The triangle captures at least `X/20` of the von Mangoldt mass for `X ≥ 200000`. -/
public theorem triangle_mass {X : ℝ} (hX : 200000 ≤ X) :
    X / 20 ≤ ∑ n ∈ range (⌊X⌋₊ + 1), vonMangoldt n * triangle X n := by
  have hx : 0 < X := by linarith
  let s := Nat.primesLE ⌊3 * X / 4⌋₊
  let t := Nat.primesLE ⌊3 * X / 8⌋₊
  have hts : t ⊆ s := Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hs : s \ t ⊆ range (⌊X⌋₊ + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1.trans
      (Nat.floor_mono (by linarith))))
  calc
    X / 20 ≤ (theta (3 * X / 4) - theta (3 * X / 8)) * (1 / 4) := by
      linarith [(ExplicitPrimeEstimates.theta_bounds_of_65536_le (3 * X / 4) (by linarith)).2,
        (ExplicitPrimeEstimates.theta_bounds_of_65536_le (3 * X / 8) (by linarith)).1]
    _ = ∑ p ∈ s \ t, log p * (1 / 4) := by
      rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, ← sum_mul, sum_sdiff_eq_sub hts]
    _ ≤ ∑ p ∈ s \ t, vonMangoldt p * triangle X p := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hps, hpt⟩ := mem_sdiff.mp hp
      obtain ⟨hpu,hp⟩ := Nat.mem_primesLE.mp hps
      have hpl : ⌊3 * X / 8⌋₊ < p := lt_of_not_ge fun h ↦ hpt (Nat.mem_primesLE.mpr ⟨h,hp⟩)
      rw [← vonMangoldt_apply_prime hp]
      exact mul_le_mul_of_nonneg_left (triangle_middle hx (Nat.lt_of_floor_lt hpl)
        ((Nat.le_floor_iff (by positivity)).mp hpu)) vonMangoldt_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
      mul_nonneg vonMangoldt_nonneg (triangle_bounds hx p).1

private lemma logWeight_mellin {σ Y : ℝ} (hσ : 0 < σ) (hY : 0 < Y) {n : ℕ} (hn : n ≠ 0) :
    mellinInv σ (fun s ↦ (s ^ 2)⁻¹) (n / Y) = (logWeight Y n : ℂ) := by
  have hp : (0 : ℝ) < n := by positivity
  have h := mellinInv_inv_sub_pow_eq_kernel (n := 1) (by decide) hσ (div_pos hp hY)
  simpa [kernel, logProfile, logWeight, hn, log_div hp.ne' hY.ne', neg_sub] using h

/-- Let `σ > 0`, `Y > 0` and suppose the Dirichlet series of `f` is absolutely convergent
at `σ`. The inverse Mellin transform of `LSeries f s / s²` on the line `Re s = σ` at `1/Y`
is the sum of `f n * logWeight Y n` for `0 ≤ n ≤ Y`. The term at zero vanishes. -/
public theorem logWeight_sum_eq_mellinInv {σ Y : ℝ} (hσ : 0 < σ) (hY : 0 < Y)
    {f : ℕ → ℂ} (hf : LSeriesSummable f (σ : ℂ)) :
    ∑ n ∈ range (⌊Y⌋₊ + 1), f n * (logWeight Y n : ℂ) =
      mellinInv σ (fun s ↦ LSeries f s * (s ^ 2)⁻¹) (1 / Y) := by
  let z (t : ℝ) : ℂ := σ + t * Complex.I
  let K (t : ℝ) := ((1 / Y : ℝ) : ℂ) ^ (-z t) * (z t ^ 2)⁻¹
  let F (n : ℕ) (t : ℝ) := LSeries.term f (z t) n * K t
  have hF (n : ℕ) (hn : n ≠ 0) (t : ℝ) : F n t =
      f n * (((n / Y : ℝ) : ℂ) ^ (-z t) * (z t ^ 2)⁻¹) := by
    simp only [F, K, LSeries.term_of_ne_zero hn, Complex.ofReal_div]
    rw [Complex.div_cpow_ofReal_nonneg zero_le_one hY.le,
      Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hY.le]
    simp only [Complex.ofReal_natCast, Complex.ofReal_one, Complex.one_cpow, Complex.cpow_neg,
      div_eq_mul_inv, mul_assoc, inv_one, one_mul]
  have hi (n : ℕ) : Integrable (F n) := by
    by_cases hn : n = 0
    · simp [F, hn]
    simp_rw [funext (hF n hn)]
    have hh := integrable_cpow_mul_inv_sub_pow (by decide : 2 ≤ 2) hσ
      (div_pos (by positivity : (0 : ℝ) < n) hY)
    simpa [z] using hh.const_mul (f n)
  have hs : Summable fun n ↦ ∫ t : ℝ, ‖F n t‖ := by
    refine (hf.norm.mul_right (∫ t : ℝ, ‖K t‖)).congr fun n ↦ ?_
    rw [← integral_const_mul]
    simp [F, LSeries.norm_term_eq, z]
  have he (n : ℕ) : f n * (logWeight Y n : ℂ) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, F n t := by
    by_cases hn : n = 0
    · simp [F, hn, logWeight]
    rw [← logWeight_mellin hσ hY hn, funext (hF n hn), integral_const_mul]
    simp only [mellinInv, z, smul_eq_mul, Complex.real_smul]
    ring
  have htail (n : ℕ) (hn : n ∉ range (⌊Y⌋₊ + 1)) : f n * (logWeight Y n : ℂ) = 0 := by
    have ht := Nat.lt_of_floor_lt (Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hn)))
    simp [logWeight, max_eq_left (sub_nonpos.mpr (log_le_log hY ht.le))]
  rw [← tsum_eq_sum (L := SummationFilter.unconditional ℕ) htail]
  simp_rw [he]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hi hs]
  simp only [mellinInv, Complex.real_smul, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [F, K, tsum_mul_right, LSeries, z]
  ring

end MathlibExt.NumberTheory.PrimeClusters
