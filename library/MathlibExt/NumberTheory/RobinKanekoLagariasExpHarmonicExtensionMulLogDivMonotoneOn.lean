/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HarmonicExtensionNatCast
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.HarmonicExtensionLogBound

/-!
# Monotonicity of `e ^ H(x) * log H(x) / x`

The function `g(x) = e ^ H(x) * log H(x) / x`, where `H` is the real extension of the
harmonic numbers, is non-decreasing on `[4, ∞)`.

The secant slope of `H` over any step of length at most one is at least `1 / (x + 1)`;
together with the upper bound `H(x) * log H(x) < x` this feeds a two-variable step lemma,
and chaining unit steps gives monotonicity on all of `[4, ∞)`.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Proposition 2
(`integers-2026-A86-prop-2`).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology MeasureTheory Real

private lemma harmonicExtension_integrand_intervalIntegrable (x : ℝ) (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (t ^ x - 1) / (t - 1)) volume 0 1 := by
  set n : ℕ := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  let f (t : ℝ) := (t ^ x - 1) / (t - 1)
  let g (t : ℝ) := ∑ k ∈ Finset.range n, t ^ k
  have hgeom (t : ℝ) (ht : t < 1) : (t ^ (n : ℝ) - 1) / (t - 1) = g t := by
    simpa only [g, Real.rpow_natCast] using (geom_sum_eq ht.ne n).symm
  have hfg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ f t ∧ f t ≤ g t := by
    have hinv : (t - 1)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr ht.2.le)
    have hpow : t ^ x ≤ 1 := by
      simpa only [rpow_zero] using rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hx
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpow) hinv
    · rw [← hgeom t ht.2]
      simpa only [f, div_eq_mul_inv] using
        mul_le_mul_of_nonpos_right
          (sub_le_sub_right (rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hxn) 1) hinv
  have hg : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun k _ ↦ continuous_id.pow k
  have hf : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hg ⊢
    refine hg.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hfg t ht).1]
    exact (hfg t ht).2
  exact hf

private lemma harmonicExtension_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    harmonicExtension x ≤ harmonicExtension y := by
  unfold harmonicExtension
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (harmonicExtension_integrand_intervalIntegrable x hx)
    (harmonicExtension_integrand_intervalIntegrable y (hx.trans hxy))
  intro t ht
  have hinv : (t - 1)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr ht.2.le)
  have hpow : t ^ y ≤ t ^ x := rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hxy
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right (sub_le_sub_right hpow 1) hinv

private lemma harmonicExtension_sub_lower (x y : ℝ) (hx : 4 ≤ x) (hxy : x ≤ y)
    (hstep : y - x ≤ 1) :
    (y - x) / (x + 1) ≤ harmonicExtension y - harmonicExtension x := by
  have hx0 : 0 < x := by linarith
  have hδ : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hneg1 : (-1 : ℝ) < x := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hfx := harmonicExtension_integrand_intervalIntegrable x (by linarith)
  have hfy := harmonicExtension_integrand_intervalIntegrable y (by linarith)
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ y - 1) / (t - 1) - (t ^ x - 1) / (t - 1))
      volume 0 1 := hfy.sub hfx
  have hxrpow : IntervalIntegrable (fun t : ℝ => t ^ x) volume (0 : ℝ) 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl hx0.le)
  have hG : IntervalIntegrable (fun t : ℝ => (y - x) * t ^ x) volume 0 1 := hxrpow.const_mul (y - x)
  have hmono : (∫ t in (0 : ℝ)..1, (y - x) * t ^ x) ≤
      ∫ t in (0 : ℝ)..1, ((t ^ y - 1) / (t - 1) - (t ^ x - 1) / (t - 1)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hG hint (fun t ht ↦ ?_)
    have hpos : 0 < t ^ x := Real.rpow_pos_of_pos ht.1 x
    have hyx : x + (y - x) = y := by ring
    have hty : t ^ y = t ^ x * t ^ (y - x) := by
      conv_lhs => rw [← hyx]
      rw [Real.rpow_add ht.1]
    have hamgm : t ^ (y - x) * (1 : ℝ) ^ (1 - (y - x)) ≤ (y - x) * t + (1 - (y - x)) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted hδ (by linarith) ht.1.le zero_le_one (by ring)
    simp only [Real.one_rpow, mul_one] at hamgm
    have hneg : t - 1 < 0 := sub_neg.mpr ht.2
    have hle : (y - x) ≤ (t ^ (y - x) - 1) / (t - 1) := by
      rw [le_div_iff_of_neg hneg]
      linarith [hamgm]
    calc (y - x) * t ^ x ≤ ((t ^ (y - x) - 1) / (t - 1)) * t ^ x :=
          mul_le_mul_of_nonneg_right hle hpos.le
      _ = (t ^ y - 1) / (t - 1) - (t ^ x - 1) / (t - 1) := by rw [hty]; ring
  have hval : (∫ t in (0 : ℝ)..1, (y - x) * t ^ x) = (y - x) / (x + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hneg1),
      Real.one_rpow, Real.zero_rpow hx1]
    ring
  have hsub : (∫ t in (0 : ℝ)..1, ((t ^ y - 1) / (t - 1) - (t ^ x - 1) / (t - 1)))
      = harmonicExtension y - harmonicExtension x := by
    have e1 : harmonicExtension y = ∫ t in (0 : ℝ)..1, (t ^ y - 1) / (t - 1) := rfl
    have e2 : harmonicExtension x = ∫ t in (0 : ℝ)..1, (t ^ x - 1) / (t - 1) := rfl
    rw [intervalIntegral.integral_sub hfy hfx, e1, e2]
  linarith [hmono, hval, hsub]

private lemma harmonicExtension_four : harmonicExtension 4 = 25 / 12 := by
  have h4H : ((harmonic 4 : ℚ) : ℝ) = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
  have h := harmonicExtension_natCast 4
  simpa only [h4H, Nat.cast_ofNat] using h

private lemma exp_log_step_real (u t k m : ℝ) (hu : 1 ≤ u) (ht : 0 ≤ t) (hk : 0 < k)
    (hkm : k ≤ m) (hincr : (m - k) * (u * log u) ≤ k * t * (u * log u + 1)) :
    exp u * log u / k ≤ exp (u + t) * log (u + t) / m := by
  have hx0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hxt : 0 < u + t := by positivity
  have hm0 : 0 < m := hk.trans_le hkm
  have hL : 0 ≤ log u := log_nonneg hu
  have hL' : 0 ≤ log (u + t) := log_nonneg (by linarith)
  have hlog := log_le_sub_one_of_pos (div_pos hx0 hxt)
  rw [log_div hx0.ne' hxt.ne'] at hlog
  have hlog' := (le_div_iff₀ hxt).mp (by linarith : log u - log (u + t) + 1 ≤ u / (u + t))
  have hd : 0 ≤ log (u + t) - log u := by nlinarith
  have hc : u + t ≤ u * (1 + t) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hc hd
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp t) (mul_nonneg hx0.le hL')
  have hinc : u * log u + t * (u * log u + 1) ≤ u * (exp t * log (u + t)) := by nlinarith
  have hinc' := mul_le_mul_of_nonneg_left hinc hk.le
  have hA : m * (u * log u) ≤ k * (u * (exp t * log (u + t))) := by linarith [hinc', hincr]
  rw [exp_add]
  apply (div_le_div_iff₀ hk hm0).mpr
  have hmul := mul_le_mul_of_nonneg_left hA (exp_pos u).le
  have hmul2 : u * ((exp u * log u) * m) ≤ u * ((exp u * exp t * log (u + t)) * k) := by
    linarith [hmul]
  have hcan : (exp u * log u) * m ≤ (exp u * exp t * log (u + t)) * k :=
    le_of_mul_le_mul_left hmul2 hx0
  exact hcan

private lemma small_step (a b : ℝ) (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ a + 1) :
    exp (harmonicExtension a) * log (harmonicExtension a) / a ≤
    exp (harmonicExtension b) * log (harmonicExtension b) / b := by
  have hx0 : 0 < a := by linarith
  have h4 : harmonicExtension 4 = 25 / 12 := harmonicExtension_four
  have hu : 1 ≤ harmonicExtension a := by
    have hle : harmonicExtension 4 ≤ harmonicExtension a :=
      harmonicExtension_mono 4 a (by norm_num) ha
    rw [h4] at hle
    linarith
  have ht : 0 ≤ harmonicExtension b - harmonicExtension a :=
    sub_nonneg.mpr (harmonicExtension_mono a b (by linarith) hab)
  have hbound : harmonicExtension a * log (harmonicExtension a) ≤ a := by
    have h9 := harmonicExtension_mul_log_lt a ha
    have hc : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
    have hxc : (0 : ℝ) < a + 6 / Real.pi ^ 2 := by linarith
    have hle : a ^ 2 / (a + 6 / Real.pi ^ 2) ≤ a := by
      rw [div_le_iff₀ hxc]
      linarith [mul_nonneg hx0.le hc.le]
    linarith [h9, hle]
  have hA0 : 0 ≤ harmonicExtension a * log (harmonicExtension a) :=
    mul_nonneg (by linarith) (log_nonneg hu)
  have hβ : b - a ≤ (harmonicExtension b - harmonicExtension a) * (a + 1) := by
    have h := harmonicExtension_sub_lower a b ha hab (by linarith)
    rwa [div_le_iff₀ (by linarith : (0 : ℝ) < a + 1)] at h
  have hstep : (b - a) * (harmonicExtension a * log (harmonicExtension a)) ≤
      ((harmonicExtension b - harmonicExtension a) * (a + 1)) *
        (harmonicExtension a * log (harmonicExtension a)) :=
    mul_le_mul_of_nonneg_right hβ hA0
  have hbound' : (a + 1) * (harmonicExtension a * log (harmonicExtension a)) ≤
      a * (harmonicExtension a * log (harmonicExtension a) + 1) := by
    linarith [hbound]
  have hstep2 : ((harmonicExtension b - harmonicExtension a) * (a + 1)) *
        (harmonicExtension a * log (harmonicExtension a)) ≤
      a * (harmonicExtension b - harmonicExtension a) *
        (harmonicExtension a * log (harmonicExtension a) + 1) := by
    have h := mul_le_mul_of_nonneg_left hbound' ht
    linarith [h]
  have hincr : (b - a) * (harmonicExtension a * log (harmonicExtension a)) ≤
      a * (harmonicExtension b - harmonicExtension a) *
        (harmonicExtension a * log (harmonicExtension a) + 1) :=
    hstep.trans hstep2
  have hmain := exp_log_step_real (harmonicExtension a) (harmonicExtension b - harmonicExtension a)
    a b hu ht hx0 hab hincr
  have hadd : harmonicExtension a + (harmonicExtension b - harmonicExtension a)
      = harmonicExtension b := by ring
  rwa [hadd] at hmain

private lemma chain : ∀ n : ℕ, ∀ x y : ℝ, 4 ≤ x → x ≤ y → y ≤ x + n →
    exp (harmonicExtension x) * log (harmonicExtension x) / x ≤
    exp (harmonicExtension y) * log (harmonicExtension y) / y := by
  intro n
  induction n with
  | zero =>
      intro x y hx hxy hyn
      simp only [Nat.cast_zero, add_zero] at hyn
      have h : y = x := le_antisymm hyn hxy
      subst h
      exact le_rfl
  | succ n ih =>
      intro x y hx hxy hyn
      by_cases h : y ≤ x + n
      · exact ih x y hx hxy h
      · have h' : x + (n : ℝ) < y := not_le.mp h
        have h1 := ih x (x + n) hx (le_add_of_nonneg_right (Nat.cast_nonneg n)) le_rfl
        have h2 := small_step (x + n) y
          (le_trans hx (le_add_of_nonneg_right (Nat.cast_nonneg n))) (le_of_lt h')
          (by have hyn' := hyn; rw [Nat.cast_add, Nat.cast_one] at hyn'; linarith)
        exact h1.trans h2

/-- **Monotonicity of $e^{H(x)} \log H(x) / x$.** With $H$ the real extension of the harmonic
numbers and $\log$ the natural logarithm, the function $g(x) = e^{H(x)} \log H(x) / x$ is
non-decreasing on $[4, \infty)$: $g(x) \le g(y)$ whenever $4 \le x \le y$.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Proposition 2
(`integers-2026-A86-prop-2`). -/
public theorem exp_harmonicExtension_mul_log_div_monotoneOn :
    MonotoneOn (fun x : ℝ => exp (harmonicExtension x) * log (harmonicExtension x) / x)
      (Set.Ici 4)
    := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  exact chain ⌈y - x⌉₊ x y hx hxy (by have h := Nat.le_ceil (y - x); linarith)


end

end MetaMathlibExt
