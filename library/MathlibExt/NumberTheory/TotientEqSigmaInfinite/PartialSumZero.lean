/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionBound
import MathlibExt.NumberTheory.LSeries.AbelContinuation

/-!
# Partial sums of `L(s, χ)` at a zero, and products of two divisor sums
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset

/-- The increment of `n ^ (-ρ)`, for `re ρ > 0` and `n ≥ 1`:
`‖(n + 1) ^ (-ρ) - n ^ (-ρ)‖ ≤ (‖ρ‖ / re ρ) (n ^ (-re ρ) - (n + 1) ^ (-re ρ))`. -/
private lemma norm_natCast_cpow_succ_sub_le {ρ : ℂ} (hρ : 0 < ρ.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-ρ) - (n : ℂ) ^ (-ρ)‖ ≤
      ‖ρ‖ / ρ.re * ((n : ℝ) ^ (-ρ.re) - ((n + 1 : ℕ) : ℝ) ^ (-ρ.re)) := by
  set a : ℝ := (n : ℝ) with ha
  set b : ℝ := ((n + 1 : ℕ) : ℝ) with hb
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast hn
  have hab : a ≤ b := by rw [ha, hb]; push_cast; linarith
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    linarith [ht.1]
  -- the complex power
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-ρ)) ((-ρ) * (t : ℂ) ^ (-ρ - 1)) t := fun t ht =>
    ((Complex.hasStrictDerivAt_cpow_const (c := -ρ)
      (Complex.ofReal_mem_slitPlane.mpr (hpos t ht))).hasDerivAt).comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ => (-ρ) * (t : ℂ) ^ (-ρ - 1)) (Set.uIcc a b) := by
    refine ContinuousOn.mul continuousOn_const fun t ht => ?_
    exact ((Complex.hasStrictDerivAt_cpow_const (c := -ρ - 1)
      (Complex.ofReal_mem_slitPlane.mpr (hpos t ht))).hasDerivAt.comp_ofReal).continuousAt
      |>.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  -- the real power
  have hderivR : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => y ^ (-ρ.re)) ((-ρ.re) * t ^ (-ρ.re - 1)) t := fun t ht =>
    Real.hasDerivAt_rpow_const (Or.inl (hpos t ht).ne')
  have hcontR : ContinuousOn (fun t : ℝ => (-ρ.re) * t ^ (-ρ.re - 1)) (Set.uIcc a b) :=
    continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t ht).ne')).continuousWithinAt
  have hFTCR := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivR hcontR.intervalIntegrable
  have hcontN : ContinuousOn (fun t : ℝ => ‖ρ‖ * t ^ (-ρ.re - 1)) (Set.uIcc a b) :=
    continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t ht).ne')).continuousWithinAt
  have hle : ‖∫ t in a..b, (-ρ) * (t : ℂ) ^ (-ρ - 1)‖ ≤ ∫ t in a..b, ‖ρ‖ * t ^ (-ρ.re - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun t ht => ?_) hcontN.intervalIntegrable
    have ht0 : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
      Complex.neg_re, Complex.one_re]
  have hval : ∫ t in a..b, ‖ρ‖ * t ^ (-ρ.re - 1) =
      ‖ρ‖ / ρ.re * (a ^ (-ρ.re) - b ^ (-ρ.re)) := by
    have h1 : ∫ t in a..b, ‖ρ‖ * t ^ (-ρ.re - 1) =
        (-(‖ρ‖ / ρ.re)) * ∫ t in a..b, (-ρ.re) * t ^ (-ρ.re - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hre : ρ.re ≠ 0 := hρ.ne'
      field_simp
    rw [h1, hFTCR]
    ring
  have hcast : ((n + 1 : ℕ) : ℂ) ^ (-ρ) - (n : ℂ) ^ (-ρ) =
      ((b : ℝ) : ℂ) ^ (-ρ) - ((a : ℝ) : ℂ) ^ (-ρ) := by
    rw [ha, hb]
    push_cast
    ring_nf
  rw [hcast, ← hFTC]
  exact hle.trans (le_of_eq hval)

/-- Summation by parts on `(Y, N]` for natural numbers `Y ≤ N`. -/
private lemma sum_Ioc_abel (A g : ℕ → ℂ) {Y N : ℕ} (h : Y ≤ N) :
    ∑ n ∈ Ioc Y N, (A n - A (n - 1)) * g n =
      A N * g N - A Y * g Y - ∑ n ∈ Ico Y N, A n * (g (n + 1) - g n) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, ih, Finset.sum_Ico_succ_top hN, Nat.add_sub_cancel]
    ring

/-- Telescoping the differences of `n ^ (-σ)` on `[Y, N)` for natural numbers `Y ≤ N`. -/
private lemma sum_Ico_rpow_sub {σ : ℝ} {Y N : ℕ} (h : Y ≤ N) :
    ∑ n ∈ Ico Y N, ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
      (Y : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ) := by
  rw [← neg_sub ((N : ℝ) ^ (-σ)), ← Finset.sum_Ico_sub (fun n : ℕ => (n : ℝ) ^ (-σ)) h,
    ← Finset.sum_neg_distrib]
  simp

/-- **Partial sums at a zero.** For a nonzero modulus `r`, a nontrivial complex Dirichlet
character `χ` modulo `r`, a zero `ρ` of `L(s, χ)` with `re ρ > 0` and an integer `Y ≥ 1`,
`‖∑_{1 ≤ k ≤ Y} χ(k) k ^ (-ρ)‖ ≤ 2 r (2 + ‖ρ‖ / re ρ) Y ^ (-re ρ)`. -/
theorem norm_partialSum_le_of_LFunction_eq_zero {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) {ρ : ℂ} (hρ : 0 < ρ.re)
    (h0 : χ.LFunction ρ = 0) {Y : ℕ} (hY : 1 ≤ Y) :
    ‖∑ k ∈ Icc 1 Y, χ k / (k : ℂ) ^ ρ‖ ≤
      2 * r * (2 + ‖ρ‖ / ρ.re) * (Y : ℝ) ^ (-ρ.re) := by
  set A : ℕ → ℂ := fun n => abelPartialSum (fun k => χ k) n with hA
  have hAb : ∀ n, ‖A n‖ ≤ 2 * r := fun n => norm_abelPartialSum_le χ hχ n
  set S : ℕ → ℂ := fun N => ∑ k ∈ Icc 1 N, χ k / (k : ℂ) ^ ρ with hS
  -- the partial sums tend to `L(ρ, χ) = 0`
  have hO : (fun n => abelPartialSum (fun k => χ k) n) =O[Filter.atTop]
      fun n => ((n : ℝ) ^ (0 : ℝ) : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (2 * r) (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.rpow_zero, norm_one, mul_one]
    exact hAb n
  have hlim := tendsto_abelContinuation_Icc (fun k => χ k) hρ hO
  rw [← LFunction_eq_abelContinuation χ hχ hρ, h0] at hlim
  have hlim' : Filter.Tendsto S Filter.atTop (nhds 0) := by
    refine hlim.congr fun N => Finset.sum_congr rfl fun k hk => ?_
    rw [LSeries.term_of_ne_zero (by have := (Finset.mem_Icc.mp hk).1; omega)]
  -- uniform bound for `S N - S Y`, `N ≥ Y`
  have hσ := hρ
  set σ := ρ.re
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hbound : ∀ N, Y ≤ N → ‖S Y - S N‖ ≤ 2 * r * (2 + ‖ρ‖ / σ) * (Y : ℝ) ^ (-σ) := by
    intro N hN
    have hdiff : S N - S Y = ∑ n ∈ Ioc Y N, (A n - A (n - 1)) * (n : ℂ) ^ (-ρ) := by
      have hI : ∀ M, Icc 1 M = Ioc 0 M := fun M => by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hS]
      simp only
      rw [hI, hI, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le Y) hN, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hAn : A n - A (n - 1) = χ n := by
        simp only [hA, abelPartialSum]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        ring
      rw [hAn, Complex.cpow_neg, div_eq_mul_inv]
    rw [norm_sub_rev, hdiff, sum_Ioc_abel A (fun n => (n : ℂ) ^ (-ρ)) hN]
    have hg : ∀ n : ℕ, 1 ≤ n → ‖(n : ℂ) ^ (-ρ)‖ = (n : ℝ) ^ (-σ) := fun n hn => by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    have hNY : (N : ℝ) ^ (-σ) ≤ (Y : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hY0 (by exact_mod_cast hN) (by linarith)
    have hN0 : 0 ≤ (N : ℝ) ^ (-σ) := by positivity
    have hsum : ‖∑ n ∈ Ico Y N, A n * (((n + 1 : ℕ) : ℂ) ^ (-ρ) - (n : ℂ) ^ (-ρ))‖ ≤
        2 * r * (‖ρ‖ / σ * ((Y : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ))) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← sum_Ico_rpow_sub hN, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hY (Finset.mem_Ico.mp hn).1
      rw [norm_mul]
      exact mul_le_mul (hAb n) (norm_natCast_cpow_succ_sub_le hρ hn1) (norm_nonneg _)
        (by positivity)
    have hsum' : ‖∑ n ∈ Ico Y N, A n * ((fun n : ℕ => (n : ℂ) ^ (-ρ)) (n + 1) -
        (fun n : ℕ => (n : ℂ) ^ (-ρ)) n)‖ ≤
        2 * r * (‖ρ‖ / σ * ((Y : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ))) := by
      simpa using hsum
    have h1 : ‖A N * (N : ℂ) ^ (-ρ)‖ ≤ 2 * r * (N : ℝ) ^ (-σ) := by
      rw [norm_mul, hg N (le_trans hY hN)]
      exact mul_le_mul_of_nonneg_right (hAb N) hN0
    have h2 : ‖A Y * (Y : ℂ) ^ (-ρ)‖ ≤ 2 * r * (Y : ℝ) ^ (-σ) := by
      rw [norm_mul, hg Y hY]
      exact mul_le_mul_of_nonneg_right (hAb Y) (by positivity)
    have hρσ : 0 ≤ ‖ρ‖ / σ := by positivity
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
      hsum').trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hNY (by positivity : (0 : ℝ) ≤ 2 * r),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0) (mul_nonneg hρσ hN0)]
  have hconv : Filter.Tendsto (fun N => ‖S Y - S N‖) Filter.atTop (nhds ‖S Y - 0‖) :=
    (tendsto_const_nhds.sub hlim').norm
  rw [sub_zero] at hconv
  exact le_of_tendsto hconv (Filter.eventually_atTop.mpr ⟨Y, hbound⟩)

/-- **Products of two divisor sums.** For finite sets `D`, `E` of positive integers, real weights
`w`, `v`, a function `f : ℕ → ℂ` with `f(m k) = f(m) f(k)` for all `m`, `k`, and natural `N`,
`∑_{1 ≤ n ≤ N} (∑_{d ∈ D, d ∣ n} w d) (∑_{e ∈ E, e ∣ n} v e) f(n)` equals
`∑_{d ∈ D} ∑_{e ∈ E} w d v e f([d, e]) ∑_{1 ≤ k ≤ N / [d, e]} f(k)`, where `[d, e]` is the lcm. -/
theorem sum_divisorSum_mul_divisorSum {D E : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d)
    (hE : ∀ e ∈ E, 1 ≤ e) (w v : ℕ → ℝ) (f : ℕ → ℂ) (hf : ∀ m k, f (m * k) = f m * f k)
    (N : ℕ) :
    ∑ n ∈ Icc 1 N, (((∑ d ∈ D, if d ∣ n then w d else 0) *
        (∑ e ∈ E, if e ∣ n then v e else 0) : ℝ) : ℂ) * f n =
      ∑ d ∈ D, ∑ e ∈ E, ((w d * v e : ℝ) : ℂ) *
        (f (Nat.lcm d e) * ∑ k ∈ Icc 1 (N / Nat.lcm d e), f k) := by
  classical
  have hexp : ∀ n, (((∑ d ∈ D, if d ∣ n then w d else 0) *
      (∑ e ∈ E, if e ∣ n then v e else 0) : ℝ) : ℂ) * f n =
      ∑ d ∈ D, ∑ e ∈ E, if Nat.lcm d e ∣ n then ((w d * v e : ℝ) : ℂ) * f n else 0 := by
    intro n
    rw [Finset.sum_mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he, Nat.lcm_dvd_iff]
  rw [Finset.sum_congr rfl fun n _ => hexp n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  set m := Nat.lcm d e with hmdef
  have hm : 0 < m := Nat.lcm_pos (hD d hd) (hE e he)
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hre : ∑ k ∈ Icc 1 (N / m), f (m * k) =
      ∑ n ∈ (Icc 1 N).filter (fun n => m ∣ n), f n := by
    refine Finset.sum_nbij' (fun k => m * k) (fun n => n / m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right m k⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm.ne' (by omega))
      · exact (Nat.mul_le_mul_left m hk2).trans (Nat.mul_div_le N m)
    · intro n hn
      obtain ⟨hn', hdvd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn'
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn2⟩
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q hm]
      rcases Nat.eq_zero_or_pos q with h | h
      · simp [h] at hn1
      · exact h
    · intro k _
      exact Nat.mul_div_cancel_left k hm
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro k _
      rfl
  rw [← hre]
  simp only [hf, Finset.mul_sum]

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
