/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities

/-!
# Bounds for the real part of the digamma function

Internal helpers for `MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds`.
With `ψ` Mathlib's `Complex.digamma`:

* `re_digamma_le_log_sub`: for real `x > 1`, `Re ψ(x) ≤ log x - 1 / (2 x)`.
* `log_sub_le_re_digamma_and_le`: for `Re s > 1` and `Im s ≠ 0`,
  `log ‖s‖ - 1 / |Im s| ≤ Re ψ(s) ≤ log ‖s‖ + 1 / (2 |Im s|)`.
* `re_digamma_le_add_sq`: for `Re s > 1`, `Re ψ(s) ≤ Re ψ(Re s) + 2 (Im s) ^ 2`.
-/

public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal

open Complex Filter Topology

/-- For `Re s > 1`, the series
`∑ (1 / (j + 1) - (Re s + j) / ((Re s + j) ^ 2 + (Im s) ^ 2))` over `j : ℕ` has sum
`Re ψ(s) + γ`. -/
private theorem hasSum_re_digamma_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) - (s.re + j) / ((s.re + j) ^ 2 + s.im ^ 2))
      ((digamma s).re + Real.eulerMascheroniConstant) := by
  have h := (hasSum_digamma_series s hs).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at h
  refine h.congr_fun fun j => ?_
  simp only [digammaSeriesTerm, Complex.sub_re]
  have h1 : (1 / ((j : ℂ) + 1)).re = 1 / ((j : ℝ) + 1) := by
    rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have h2 : (1 / ((j : ℂ) + s)).re = (s.re + j) / ((s.re + j) ^ 2 + s.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add]
    ring_nf
  rw [h1, h2]

/-- For `Re s > 1`, the partial sums of the series of `hasSum_re_digamma_series` tend to
`Re ψ(s) + γ`. -/
private theorem tendsto_sum_re_digamma_series {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J,
        (1 / ((j : ℝ) + 1) - (s.re + j) / ((s.re + j) ^ 2 + s.im ^ 2))) atTop
      (𝓝 ((digamma s).re + Real.eulerMascheroniConstant)) :=
  (hasSum_re_digamma_series hs).tendsto_sum_nat

private theorem sum_range_one_div_succ (J : ℕ) :
    ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) = (harmonic J : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  push_cast
  rfl

/-- For `a ≥ 0`, `harmonic J - log (J + a) → γ` as `J → ∞`. -/
private theorem tendsto_harmonic_sub_log_add (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun J : ℕ => (harmonic J : ℝ) - Real.log (J + a)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun J : ℕ => Real.log (J + a) - Real.log J) atTop (𝓝 0) := by
    have h3 : Tendsto (fun J : ℕ => Real.log (1 + a / J)) atTop (𝓝 0) := by
      have hc : Tendsto (fun J : ℕ => 1 + a / (J : ℝ)) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_div_atTop_nhds_zero_nat a).const_add 1
      rw [add_zero] at hc
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp hc
      rwa [Real.log_one] at this
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [← Real.log_div (by positivity) hJ0.ne', add_div, div_self hJ0.ne']
  have := h1.sub h2
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun J => ?_)
  ring

/-- For real `x`, `1 / (2 (x + J)) → 0` as `J → ∞`. -/
private theorem tendsto_one_div_two_mul_add (x : ℝ) :
    Tendsto (fun J : ℕ => 1 / (2 * (x + J))) atTop (𝓝 0) := by
  have h : Tendsto (fun J : ℕ => 2 * (x + (J : ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  have := h.inv_tendsto_atTop
  simp only [one_div]
  exact this

/-- The trapezoid inequality `log (a + 1) - log a ≤ (1 / a + 1 / (a + 1)) / 2` for `a > 0`. -/
private theorem log_add_one_sub_log_le {a : ℝ} (ha : 0 < a) :
    Real.log (a + 1) - Real.log a ≤ (1 / a + 1 / (a + 1)) / 2 := by
  have h := Real.log_lt_half_sub_inv (x := (a + 1) / a) (by rw [lt_div_iff₀ ha]; linarith)
  rw [Real.log_div (by linarith) ha.ne'] at h
  have : ((a + 1) / a - ((a + 1) / a)⁻¹) / 2 = (1 / a + 1 / (a + 1)) / 2 := by
    field_simp; ring
  linarith

-- For every real `x > 1`, `Re ψ(x) ≤ log x - 1 / (2 x)`, where `ψ` is Mathlib's
-- `Complex.digamma`.
theorem re_digamma_le_log_sub {x : ℝ} (hx : 1 < x) :
    (digamma x).re ≤ Real.log x - 1 / (2 * x) := by
  have hs : 1 < (x : ℂ).re := by simpa using hx
  have hlim := tendsto_sum_re_digamma_series hs
  have hsum : ∀ J : ℕ, Real.log (x + J) - Real.log x + (1 / x - 1 / (x + J)) / 2 ≤
      ∑ j ∈ Finset.range J, 1 / (x + j) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have h := log_add_one_sub_log_le (a := x + J) (by positivity)
      push_cast
      rw [show x + ((J : ℝ) + 1) = x + J + 1 by ring]
      linarith
  have hbound : ∀ J : ℕ, ∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1) -
      ((x : ℂ).re + j) / (((x : ℂ).re + j) ^ 2 + (x : ℂ).im ^ 2)) ≤
      (harmonic J : ℝ) - Real.log (J + x) + Real.log x - 1 / (2 * x) + 1 / (2 * (x + J)) := by
    intro J
    have h1 : ∀ j : ℕ, ((x : ℂ).re + j) / (((x : ℂ).re + j) ^ 2 + (x : ℂ).im ^ 2) = 1 / (x +
        j) := by
      intro j
      have : 0 < x + j := by positivity
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      field_simp
      ring
    simp only [h1]
    rw [Finset.sum_sub_distrib, sum_range_one_div_succ]
    have := hsum J
    rw [add_comm (J : ℝ) x]
    have h3 : (1 / x - 1 / (x + J)) / 2 = 1 / (2 * x) - 1 / (2 * (x + J)) := by
      field_simp
    linarith
  have hlim2 : Tendsto (fun J : ℕ => (harmonic J : ℝ) - Real.log (J + x) + Real.log x -
      1 / (2 * x) + 1 / (2 * (x + J))) atTop
      (𝓝 (Real.eulerMascheroniConstant + Real.log x - 1 / (2 * x) + 0)) :=
    (((tendsto_harmonic_sub_log_add x (by linarith)).add_const _).sub_const _).add
      (tendsto_one_div_two_mul_add x)
  have := le_of_tendsto_of_tendsto' hlim hlim2 hbound
  linarith

-- For every complex number `s` with `Re s > 1` and `Im s ≠ 0`,
-- `log ‖s‖ - 1 / |Im s| ≤ Re ψ(s) ≤ log ‖s‖ + 1 / (2 |Im s|)`.
theorem log_sub_le_re_digamma_and_le {s : ℂ} (hs : 1 < s.re) (hy : s.im ≠ 0) :
    Real.log ‖s‖ - 1 / |s.im| ≤ (digamma s).re ∧
      (digamma s).re ≤ Real.log ‖s‖ + 1 / (2 * |s.im|) := by
  set x := s.re with hx
  set y := s.im with hyd
  set Y := |y| with hY
  have hY0 : 0 < Y := abs_pos.mpr hy
  have hx0 : 0 < x := by linarith
  have hyY : y ^ 2 = Y ^ 2 := (sq_abs y).symm
  set f : ℝ → ℝ := fun u => (x + u) / ((x + u) ^ 2 + y ^ 2) with hf
  set F : ℝ → ℝ := fun u => Real.log ((x + u) ^ 2 + y ^ 2) / 2 with hF
  set Mx := 1 / (2 * Y) with hMx
  have hden : ∀ u, 0 < (x + u) ^ 2 + y ^ 2 := fun u => by positivity
  have hFd : ∀ u, HasDerivAt F (f u) u := by
    intro u
    have h1 : HasDerivAt (fun u => (x + u) ^ 2 + y ^ 2) (2 * (x + u)) u := by
      have := (((hasDerivAt_id' u).const_add x).pow 2).add_const (y ^ 2)
      convert this using 1
      norm_num
    have h2 := (h1.log (hden u).ne').div_const 2
    convert h2 using 1
    simp only [hf]
    field_simp
  have hfc : Continuous f := by
    simp only [hf]
    exact Continuous.div (by fun_prop) (by fun_prop) fun u => (hden u).ne'
  have hint : ∀ a b : ℝ, ∫ u in a..b, f u = F b - F a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hFd u) (hfc.intervalIntegrable a b)
  have hf0 : ∀ u, 0 ≤ u → 0 ≤ f u := fun u hu => by
    simp only [hf]; exact div_nonneg (by linarith) (hden u).le
  have hfM : ∀ u, f u ≤ Mx := fun u => by
    simp only [hf, hMx]
    rw [div_le_div_iff₀ (hden u) (by positivity)]
    nlinarith [sq_nonneg (x + u - Y)]
  have hmono_gen : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ Y →
      a / (a ^ 2 + y ^ 2) ≤ b / (b ^ 2 + y ^ 2) := by
    intro a b ha hab hb
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hab' : a * b ≤ y ^ 2 := by rw [hyY]; nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab')]
  have hanti_gen : ∀ a b : ℝ, Y ≤ a → a ≤ b → b / (b ^ 2 + y ^ 2) ≤ a / (a ^ 2 + y ^ 2) := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hab' : y ^ 2 ≤ a * b := by rw [hyY]; nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab')]
  set m : ℕ := ⌊Y - x⌋₊ with hm
  have hm1 : Y - x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (0 + m)) := by
    intro u hu v hv huv
    rw [zero_add] at hu hv
    simp only [hf]
    rcases le_or_gt 0 (Y - x) with hYx | hYx
    · have hmle : (m : ℝ) ≤ Y - x := Nat.floor_le hYx
      exact hmono_gen _ _ (by linarith [hu.1]) (by linarith) (by linarith [hv.2])
    · have hm0 : m = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have hv0 : v = 0 := by have := hv.2; rw [hm0] at this; push_cast at this; linarith [hv.1]
      have hu0 : u = 0 := by have := hu.2; rw [hm0] at this; push_cast at this; linarith [hu.1]
      rw [hu0, hv0]
  have hanti : ∀ n : ℕ, AntitoneOn f (Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) + n)) := by
    intro n u hu v hv huv
    simp only [hf]
    push_cast at hu hv
    exact hanti_gen _ _ (by linarith [hu.1]) (by linarith)
  have hE : ∀ n : ℕ, -Mx ≤ (∑ j ∈ Finset.range (m + 1 + n), f j) -
        ∫ u in (0 : ℝ)..((m + 1 + n : ℕ) : ℝ), f u ∧
      (∑ j ∈ Finset.range (m + 1 + n), f j) -
        ∫ u in (0 : ℝ)..((m + 1 + n : ℕ) : ℝ), f u ≤ 2 * Mx := by
    intro n
    have hS : ∑ j ∈ Finset.range (m + 1 + n), f j = ∑ j ∈ Finset.range m, f j + f m +
        ∑ i ∈ Finset.range n, f (((m + 1 : ℕ) : ℝ) + i) := by
      rw [Finset.sum_range_add, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring_nf
    have hI : ∫ u in (0 : ℝ)..((m + 1 + n : ℕ) : ℝ), f u = (∫ u in (0 : ℝ)..(m : ℝ), f u) +
        (∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), f u) +
        ∫ u in ((m + 1 : ℕ) : ℝ)..((m + 1 : ℕ) + n), f u := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
          (hfc.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
          (hfc.intervalIntegrable _ _)]
      push_cast; ring_nf
    have h1 := hmono.sum_le_integral
    have h2 := hmono.integral_le_sum
    have h3 := (hanti n).integral_le_sum
    have h4 := (hanti n).sum_le_integral
    have ht1 : ∑ i ∈ Finset.range m, f (0 + ((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range m, f i + f m - f 0 := by
      have := Finset.sum_range_succ' (fun i : ℕ => f i) m
      rw [Finset.sum_range_succ] at this
      push_cast at this ⊢
      simp only [zero_add] at this ⊢
      linarith
    have ht2 : ∑ i ∈ Finset.range n, f (((m + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range n, f (((m + 1 : ℕ) : ℝ) + i) + f (((m + 1 : ℕ) : ℝ) + n) -
          f (((m + 1 : ℕ) : ℝ) + 0) := by
      have := Finset.sum_range_succ' (fun i : ℕ => f (((m + 1 : ℕ) : ℝ) + i)) n
      rw [Finset.sum_range_succ] at this
      simp only [Nat.cast_zero] at this
      push_cast at this ⊢
      linarith
    simp only [zero_add] at h1 h2 ht1
    rw [ht1] at h2
    rw [ht2] at h4
    have hmid0 : 0 ≤ ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), f u :=
      intervalIntegral.integral_nonneg (by push_cast; linarith) fun u hu =>
        hf0 u (le_trans (Nat.cast_nonneg m) hu.1)
    have hmidM : ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), f u ≤ Mx := by
      have h := intervalIntegral.integral_mono_on (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
        (f := f) (g := fun _ => Mx) (μ := MeasureTheory.volume) (by push_cast; linarith)
        (hfc.intervalIntegrable _ _) intervalIntegrable_const fun u _ => hfM u
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      have h' : (((m + 1 : ℕ) : ℝ) - m) = 1 := by push_cast; ring
      rw [h', one_mul] at h
      exact h
    have hfm : f m ≤ Mx := hfM m
    have hfm1 : f (((m + 1 : ℕ) : ℝ) + 0) ≤ Mx := hfM _
    have hf00 : 0 ≤ f 0 := hf0 0 le_rfl
    have hfJ : 0 ≤ f (((m + 1 : ℕ) : ℝ) + n) := hf0 _ (by positivity)
    rw [hS, hI]
    constructor <;> linarith
  -- limits
  have hP := tendsto_sum_re_digamma_series hs
  simp only [← hx, ← hyd] at hP
  have hQ : Tendsto (fun J : ℕ => (harmonic J : ℝ) - (F J - F 0)) atTop
      (𝓝 (Real.eulerMascheroniConstant + F 0)) := by
    have h1 := tendsto_harmonic_sub_log_add x hx0.le
    have h2 : Tendsto (fun J : ℕ => Real.log (1 + y ^ 2 / (x + J) ^ 2) / 2) atTop (𝓝 0) := by
      have hc : Tendsto (fun J : ℕ => 1 + y ^ 2 / (x + (J : ℝ)) ^ 2) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have : Tendsto (fun J : ℕ => (x + (J : ℝ)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).comp
            (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
        exact this.const_div_atTop _
      rw [add_zero] at hc
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hc).div_const 2
      simpa [Real.log_one] using this
    have := (h1.sub h2).add_const (F 0)
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun J => ?_)
    simp only [hF]
    have hJx : 0 < x + J := by positivity
    have : (x + (J : ℝ)) ^ 2 + y ^ 2 = (x + J) ^ 2 * (1 + y ^ 2 / (x + J) ^ 2) := by
      field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_comm (J : ℝ) x]
    push_cast
    ring
  have hEl : Tendsto (fun J : ℕ => (∑ j ∈ Finset.range J, f j) - ∫ u in (0 : ℝ)..(J : ℝ), f u)
      atTop (𝓝 ((Real.eulerMascheroniConstant + F 0) -
        ((digamma s).re + Real.eulerMascheroniConstant))) := by
    refine (hQ.sub hP).congr' (Eventually.of_forall fun J => ?_)
    change (harmonic J : ℝ) - (F J - F 0) - ∑ j ∈ Finset.range J,
        (1 / ((j : ℝ) + 1) - (x + j) / ((x + j) ^ 2 + y ^ 2)) =
      (∑ j ∈ Finset.range J, f j) - ∫ u in (0 : ℝ)..(J : ℝ), f u
    rw [hint 0 J, Finset.sum_sub_distrib, sum_range_one_div_succ]
    ring
  have hsub := (tendsto_add_atTop_iff_nat (m + 1)).mpr hEl
  have hlow := ge_of_tendsto hsub (Eventually.of_forall fun n => by
    have h := (hE n).1
    rw [show m + 1 + n = n + (m + 1) by ring] at h
    exact h)
  have hup := le_of_tendsto hsub (Eventually.of_forall fun n => by
    have h := (hE n).2
    rw [show m + 1 + n = n + (m + 1) by ring] at h
    exact h)
  have hF0 : F 0 = Real.log ‖s‖ := by
    simp only [hF, add_zero]
    have h2 : ‖s‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hx, hyd]; ring
    rw [← h2, Real.log_pow]
    push_cast
    ring
  have h2Mx : 2 * Mx = 1 / Y := by rw [hMx]; field_simp
  rw [hF0] at hlow hup
  constructor
  · linarith
  · rw [hMx] at hlow
    linarith

-- For every complex number `s` with `Re s > 1`, `Re ψ(s) ≤ Re ψ(Re s) + 2 (Im s) ^ 2`.
theorem re_digamma_le_add_sq {s : ℂ} (hs : 1 < s.re) :
    (digamma s).re ≤ (digamma (s.re : ℂ)).re + 2 * s.im ^ 2 := by
  have hs' : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have h1 := hasSum_re_digamma_series hs
  have h2 := hasSum_re_digamma_series hs'
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h2
  have hd := h1.sub h2
  have hz : HasSum (fun j : ℕ => s.im ^ 2 * (1 / ((j : ℝ) + 1) ^ 2)) (s.im ^ 2 * (Real.pi ^ 2 /
      6)) := by
    refine HasSum.mul_left _ ?_
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Finset.sum_range_one] using this
  have hle := hasSum_le (fun j => ?_) hd hz
  · have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
      have := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have hy2 : 0 ≤ s.im ^ 2 := sq_nonneg _
    nlinarith
  · have hj : (0 : ℝ) < s.re + j := by positivity
    have hj1 : (j : ℝ) + 1 ≤ s.re + j := by linarith
    have hden : 0 < (s.re + j) ^ 2 + s.im ^ 2 := by positivity
    have key : (1 / ((j : ℝ) + 1) - (s.re + j) / ((s.re + j) ^ 2 + s.im ^ 2)) -
        (1 / ((j : ℝ) + 1) - (s.re + j) / ((s.re + j) ^ 2 + 0 ^ 2)) =
        s.im ^ 2 / ((s.re + j) * ((s.re + j) ^ 2 + s.im ^ 2)) := by
      field_simp
      ring
    rw [key]
    rw [div_le_iff₀ (by positivity)]
    have hjj : ((j : ℝ) + 1) ^ 2 ≤ (s.re + j) * ((s.re + j) ^ 2 + s.im ^ 2) := by
      nlinarith [sq_nonneg s.im, mul_le_mul hj1 hj1 (by positivity) hj.le]
    have hj2 : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
    calc s.im ^ 2 = s.im ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1) ^ 2 := by
          field_simp
      _ ≤ s.im ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) * ((s.re + j) * ((s.re + j) ^ 2 + s.im ^ 2)) := by
          gcongr

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal
