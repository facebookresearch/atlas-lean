/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.SmoothedSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shifting the first Riesz integral

Bound the shifted vertical integral using an arctangent integral, so the
estimate does not lose a factor of the height. Treat the principal part
at one by the difference of two first Riesz integrals.
-/

open Complex intervalIntegral Set
noncomputable section

namespace PerronKernel

variable {x d c T M : ℝ} {F : ℂ → ℂ}

private lemma denominator (hd : 0 < d) (t : ℝ) :
    t^2 + d^2 ≤ ‖(d : ℂ) + t * I‖ * ‖(d : ℂ) + t * I + 1‖ := by
  have e : ‖(d : ℂ) + t * I‖ ^ 2 = t ^ 2 + d ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  have h : ‖(d : ℂ) + t * I‖ ^ 2 ≤ ‖(d : ℂ) + t * I + 1‖ ^ 2 := by
    rw [e, Complex.sq_norm, normSq_apply]
    simp
    nlinarith
  rw [← e, sq]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq h (norm_nonneg _)) (norm_nonneg _)

private lemma left_edge (hx : 0 < x) (hd : 1 / 2 ≤ d) (ht : 0 ≤ T) (hm : 0 ≤ M)
    (hF : ∀ t : ℝ, |t| ≤ T → ‖F (d + t * I)‖ ≤ M) :
    ‖vertical (fun s ↦ F s * riesz x s) d T‖ ≤ 2 * M * x ^ d * Real.pi := by
  have hp : 0 < d := by linarith
  have hxp := Real.rpow_pos_of_pos hx d
  let g := fun t : ℝ ↦ 2 * M * x ^ d * (d / (t^2 + d^2))
  have hg : Continuous g := continuous_const.mul
    (continuous_const.div (by fun_prop) (fun t ↦ by positivity))
  refine (norm_integral_le_of_norm_le (g := g) (by linarith : -T ≤ T) ?_
    (hg.intervalIntegrable _ _)).trans ?_
  · filter_upwards with t ht'
    have h := hF t (abs_le.mpr ⟨ht'.1.le, ht'.2⟩)
    rw [norm_mul, riesz, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    have hp' : 0 < t^2 + d^2 := by positivity
    refine (mul_le_mul h
      (div_le_div_of_nonneg_left hxp.le hp' (denominator hp t)) (by positivity) hm).trans ?_
    unfold g
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp'.le
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hm hxp.le)]
  · unfold g
    rw [integral_const_mul, PerronKernel.integral_div_add_sq hp.ne']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.arctan_lt_pi_div_two (T / d), Real.neg_pi_div_two_lt_arctan (-T / d)]

/-- Let $x ≥ 1$, $1/2 ≤ d ≤ c ≤ 2$, $T ≥ 4$, and $M ≥ 0$. If $F$ is complex differentiable
with $|F| ≤ M$ on $d ≤ \Re s ≤ c$, $|\Im s| ≤ T$, then the integral of $F(s)x^s/(s(s+1))$ at
$c$ over heights $[-T,T]$ has norm at most $2π M x^d+8M x^c/T^2$. -/
public theorem shift_riesz (hx : 1 ≤ x) (hd : 1 / 2 ≤ d) (hdc : d ≤ c)
    (hc : c ≤ 2) (hT : 4 ≤ T) (hm : 0 ≤ M)
    (hF : ∀ s : ℂ, |s.im| ≤ T → d ≤ s.re → s.re ≤ c →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M) :
    ‖vertical (fun s ↦ F s * riesz x s) c T‖ ≤
      2 * M * x ^ d * Real.pi + 8 * M * x ^ c / T^2 := by
  have ht : 0 < T := by linarith
  have hp : 0 < x := by linarith
  let G := fun s ↦ F s * riesz x s
  have h (u t : ℝ) (hu : u ∈ Icc d c) (ht : |t| ≤ T) : ‖F (u + t * I)‖ ≤ M := by
    exact (hF _ (by simpa using ht) (by simpa using hu.1) (by simpa using hu.2)).2
  have hv := left_edge hp hd ht.le hm (h d · ⟨le_rfl, hdc⟩ ·)
  have hh (t : ℝ) (he : |t| = T) : ‖horizontal G d c t‖ ≤ 4 * M * x ^ c / T^2 := by
    refine (norm_integral_le_of_norm_le_const (C := M * (2 * x ^ c / T^2)) ?_).trans ?_
    · intro u hu
      have hu' := uIoc_subset_uIcc hu
      rw [uIcc_of_le hdc] at hu'
      have hn : T ≤ ‖(u : ℂ) + t * I‖ := by simpa [he] using abs_im_le_norm ((u : ℂ) + t * I)
      unfold G
      rw [norm_mul]
      refine mul_le_mul (h u t hu' he.le) ((norm_riesz_le hp hT hn).trans ?_) (norm_nonneg _) hm
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      gcongr
      exact hu'.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hdc)]
      refine (mul_le_mul_of_nonneg_left (show c - d ≤ 2 by linarith)
        (by positivity : 0 ≤ M * (2 * x ^ c / T^2))).trans_eq ?_
      ring
  have hG : DifferentiableOn ℂ G (uIcc d c ×ℂ uIcc (-T) T) := by
    rw [uIcc_of_le hdc, uIcc_of_le (by linarith : -T ≤ T)]
    intro s hs
    have hs' : 0 < s.re := by linarith [hs.1.1]
    have h₀ : s ≠ 0 := by intro e; rw [e, zero_re] at hs'; linarith
    have h₁ : s + 1 ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      rw [add_re, one_re, zero_re] at this
      linarith
    have hz := differentiableAt_id (𝕜 := ℂ) (x := s)
    refine ((hF s (abs_le.mpr hs.2) hs.1.1 hs.1.2).1.mul ?_).differentiableWithinAt
    exact (hz.const_cpow (.inl (ofReal_ne_zero.mpr hp.ne'))).div
      (hz.mul (hz.add_const 1)) (mul_ne_zero h₀ h₁)
  have he : horizontal G d c (-T) - horizontal G d c T + I * vertical G c T -
      I * vertical G d T = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨d, -T⟩ ⟨c, T⟩ hG
  have e : I * vertical G c T =
      I * vertical G d T - (horizontal G d c (-T) - horizontal G d c T) := by
    linear_combination he
  change ‖vertical G c T‖ ≤ _
  rw [← one_mul ‖vertical G c T‖, ← norm_I, ← norm_mul, e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans ?_))
  · rwa [norm_mul, norm_I, one_mul]
  · refine (add_le_add (hh _ (by rw [abs_neg, abs_of_pos ht])) (hh T (abs_of_pos ht))).trans_eq ?_
    ring

private lemma pole_split (hx : 0 < x) (hc : 1 < c) (T : ℝ) :
    vertical (fun s ↦ (s - 1)⁻¹ * riesz x s) c T =
      (x * vertical (riesz x) (c - 1) T - vertical (riesz x) c T) / 2 := by
  have hc' : 0 < c - 1 := by linarith
  have hc₀ : 0 < c := by linarith
  unfold vertical
  have hi : Continuous fun t : ℝ ↦ (x : ℂ) * riesz x (↑(c - 1) + t * I) :=
    continuous_const.mul (continuous_riesz_line hx hc')
  rw [← integral_const_mul, ← integral_sub
    (hi.intervalIntegrable _ _)
    ((continuous_riesz_line hx hc₀).intervalIntegrable _ _), ← integral_div]
  refine integral_congr fun t _ ↦ ?_
  let s : ℂ := c + t * I
  have hs : s.re = c := by simp [s]
  have h₀ : s ≠ 0 := by intro e; rw [e, zero_re] at hs; linarith
  have h₁ : s - 1 ≠ 0 := by intro e; rw [sub_eq_zero.mp e, one_re] at hs; linarith
  have h₂ : s + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    rw [add_re, one_re, zero_re, hs] at this
    linarith
  have h : (↑(c - 1) : ℂ) + t * I = s - 1 := by unfold s; push_cast; ring
  have hn := ofReal_ne_zero.mpr hx.ne'
  rw [h]
  change (s - 1)⁻¹ * riesz x s = (x * riesz x (s - 1) - riesz x s) / 2
  unfold riesz
  rw [cpow_sub _ _ hn, cpow_one, sub_add_cancel]
  field_simp
  ring

/-- For $x ≥ 1$, $1<c ≤ 2$, and $T ≥ 4$, use `smoothed_perron` to bound the difference between
the integral of $x^s/((s-1)s(s+1))$ at $c$ over heights $[-T,T]$ and $πx$ by $12x^c/T+2π$. -/
public theorem pole_riesz (hx : 1 ≤ x) (hc : 1 < c) (hu : c ≤ 2) (hT : 4 ≤ T) :
    ‖vertical (fun s ↦ (s - 1)⁻¹ * riesz x s) c T - Real.pi * (x : ℂ)‖ ≤
      12 * x ^ c / T + 2 * Real.pi := by
  have hp : 0 < x := by linarith
  let m := (2 * Real.pi * (1 - 1 / x) : ℝ)
  have hm : 0 ≤ 1 - 1 / x := sub_nonneg.mpr (div_le_one_of_le₀ hx hp.le)
  have h (u : ℝ) (hu : 0 < u) (hu' : u ≤ 2) :
      ‖vertical (riesz x) u T - m‖ ≤ 12 * x ^ u / T := by
    simpa only [max_eq_left hm, m, ofReal_mul, ofReal_ofNat] using smoothed_perron hp hu hu' hT
  have h₁ : ‖(x : ℂ) * (vertical (riesz x) (c - 1) T - m)‖ ≤ 12 * x ^ c / T := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left
      (h _ (by linarith : 0 < c - 1) (by linarith)) hp.le).trans_eq ?_
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  have h₂ : ‖(x : ℂ) * m - m - 2 * Real.pi * x‖ ≤ 4 * Real.pi := by
    have e : x * m - m - 2 * Real.pi * x = -(2 * Real.pi) - m := by
      unfold m
      field_simp
      ring
    rw [← ofReal_mul, ← ofReal_sub, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul,
      ← ofReal_sub, e, norm_real, Real.norm_eq_abs, abs_le]
    have hmp : 0 ≤ m := mul_nonneg (by positivity) hm
    have hmu : m ≤ 2 * Real.pi :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    constructor <;> linarith [Real.pi_pos]
  rw [pole_split hp hc]
  have e : (x * vertical (riesz x) (c - 1) T - vertical (riesz x) c T) / 2 -
      Real.pi * (x : ℂ) = ((x : ℂ) * (vertical (riesz x) (c - 1) T - m) -
      (vertical (riesz x) c T - m) + ((x : ℂ) * m - m - 2 * Real.pi * x)) / 2 := by ring
  rw [e, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h₁ (h c (by linarith) hu))) h₂).trans_eq ?_)
  ring

end PerronKernel
