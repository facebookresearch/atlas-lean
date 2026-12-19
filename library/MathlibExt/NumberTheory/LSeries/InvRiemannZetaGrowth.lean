/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.RiemannZetaGrowthBounds
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# A polynomial bound for `1/ζ` near the line `Re s = 1`

In a vertical strip `1 ≤ Re s ≤ σ₁`, away from the real axis, `|1/ζ(s)|` is at most a constant
times a power of `|Im s|`.

## Proof

Mertens' inequality `|ζ(σ)|³ |ζ(σ + it)|⁴ |ζ(σ + 2it)| ≥ 1` for `σ > 1`
(`DirichletCharacter.norm_LFunction_product_ge_one` for the trivial character modulo `1`), with
`|ζ(σ)| ≤ 1/(σ - 1) + 2` and the polynomial bound for `ζ(σ + 2it)`
(`MetaMathlibExt.exists_norm_riemannZeta_le_rpow`), bounds `|ζ(σ + it)|` below by a power of
`σ - 1` over a power of `|t|`. For `σ` close to `1`, the polynomial bound for `ζ'`
(`MetaMathlibExt.exists_norm_deriv_riemannZeta_le_rpow`) compares `ζ(σ + it)` with
`ζ(1 + x + it)` for `x` a negative power of `|t|`.

## Main results

* `MetaMathlibExt.exists_norm_inv_riemannZeta_le_rpow`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex

namespace InvRiemannZetaGrowth

-- Mertens' inequality for `ζ`: `|ζ(1 + x)|³ |ζ(1 + x + iy)|⁴ |ζ(1 + x + 2iy)| ≥ 1` for `x > 0`.
private lemma one_le_norm_zeta_prod {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + x)‖ ^ 3 * ‖riemannZeta (1 + x + I * y)‖ ^ 4 *
      ‖riemannZeta (1 + x + 2 * I * y)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
  simp only [DirichletCharacter.LFunctionTrivChar, one_pow,
    DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_pow] at h
  exact h

-- `|ζ(1 + x)| ≤ 1/x + 2` for `x > 0`.
private lemma norm_zeta_one_add_le {x : ℝ} (hx : 0 < x) :
    ‖riemannZeta (1 + x)‖ ≤ 1 / x + 2 := by
  have hre : (0 : ℝ) < ((1 : ℂ) + x).re := by simp; linarith
  have hne : (1 : ℂ) + x ≠ 1 := by
    intro h; have := congrArg re h; simp at this; linarith
  have h := norm_riemannZeta_le_of_re_pos hre hne
  have h1 : ‖(1 : ℂ) + x - 1‖ = x := by simp [abs_of_pos hx]
  have h2 : ‖(1 : ℂ) + x‖ / ((1 : ℂ) + x).re = 1 := by
    have : ((1 : ℂ) + x) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), ofReal_re,
      div_self (by linarith)]
  rw [h1, h2] at h
  linarith

-- From `1/C ≤ z⁴` with `1 ≤ C` and `z > 0`: `1/z ≤ C`.
private lemma inv_le_of_inv_le_pow_four {z C : ℝ} (hz : 0 < z) (hC : 1 ≤ C)
    (h : 1 / C ≤ z ^ 4) : z⁻¹ ≤ C := by
  rcases le_or_gt 1 z with h1 | h1
  · exact (inv_le_one_of_one_le₀ h1).trans hC
  · have hz4 : 0 < z ^ 4 := by positivity
    have : z⁻¹ ^ 4 ≤ C := by
      rw [inv_pow]
      rw [div_le_iff₀ (by linarith)] at h
      rw [inv_le_iff_one_le_mul₀ hz4]
      linarith [mul_comm (z ^ 4) C]
    have hge : z⁻¹ ≤ z⁻¹ ^ 4 := by
      have hzi : 1 ≤ z⁻¹ := one_le_inv₀ hz |>.2 h1.le
      calc z⁻¹ = z⁻¹ ^ 1 := (pow_one _).symm
        _ ≤ z⁻¹ ^ 4 := pow_le_pow_right₀ hzi (by norm_num)
    linarith

end InvRiemannZetaGrowth

open InvRiemannZetaGrowth in
/-- **A polynomial bound for `1/ζ` near `Re s = 1`.** For every real `σ₁` there are `C, A ≥ 0`
with `|1/ζ(s)| ≤ C |Im s|^A` for every `s` with `1 ≤ Re s ≤ σ₁` and `|Im s| ≥ 2`.

Source: T. Tao, *254A, Notes 2: Complex-analytic multiplicative number theory*, (36), Mertens'
inequality `|ζ(σ)|³ |ζ(σ + it)|⁴ |ζ(σ + 2it)| ≥ 1` for `σ > 1`, and (11),
`|ζ(σ)| ≤ 1/(σ - 1) + O(1)`; with a polynomial bound for `ζ'` near `Re s = 1` in place of the
logarithmic bounds there, which gives a polynomial rather than logarithmic bound. -/
theorem exists_norm_inv_riemannZeta_le_rpow (σ₁ : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ σ₁ → 2 ≤ |w.im| →
      ‖(riemannZeta w)⁻¹‖ ≤ C * |w.im| ^ A := by
  set σ₂ := max σ₁ 2
  obtain ⟨C₀, A₀, hC₀, hA₀, hz⟩ :=
    exists_norm_riemannZeta_le_rpow (σ₀ := 1 / 2) (by norm_num) σ₂
  obtain ⟨C₁, A₁, hC₁, hA₁, hd⟩ := exists_norm_deriv_riemannZeta_le_rpow σ₂
  set D : ℝ := (C₀ + 1) * 2 ^ A₀
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (by norm_num) hA₀)
  set B : ℝ := A₀ + 4 * A₁
  set K : ℝ := 432 * D * C₁ ^ 4 + 1
  have hK : 1 ≤ K := by have : 0 ≤ 432 * D * C₁ ^ 4 := by positivity
                        linarith
  refine ⟨432 * D * K ^ 3, A₀ + 3 * B, by positivity, by positivity, fun w h1 h2 him => ?_⟩
  set t := w.im
  set T := |t|
  have hT : 2 ≤ T := him
  have hT0 : 0 < T := by linarith
  have hTB : 1 ≤ T ^ B := Real.one_le_rpow (by linarith) (by positivity)
  have hTA₀ : 0 < T ^ A₀ := Real.rpow_pos_of_pos hT0 _
  have hTA₁ : 0 ≤ T ^ A₁ := (Real.rpow_pos_of_pos hT0 _).le
  have hσ₂ : 2 ≤ σ₂ := le_max_right _ _
  set x : ℝ := 1 / (K * T ^ B)
  have hKT : 0 < K * T ^ B := by positivity
  have hx0 : 0 < x := by positivity
  have hxK : x * (K * T ^ B) = 1 := by simp only [x]; field_simp
  have hx1 : x ≤ 1 := by
    rw [div_le_one hKT]; nlinarith
  -- `|ζ(1 + x' + 2it)| ≤ D T^{A₀}`
  have hz2 : ∀ x' : ℝ, 0 < x' → 1 + x' ≤ σ₂ →
      ‖riemannZeta (1 + x' + 2 * I * t)‖ ≤ D * T ^ A₀ := by
    intro x' hx' hle
    have hre : (1 + x' + 2 * I * t : ℂ).re = 1 + x' := by simp
    have him2 : (1 + x' + 2 * I * t : ℂ).im = 2 * t := by simp
    have h := hz _ (by rw [hre]; linarith) (by rw [hre]; exact hle)
      (by rw [him2, abs_mul, abs_two]; linarith)
    rw [him2, abs_mul, abs_two, Real.mul_rpow (by norm_num) (abs_nonneg _)] at h
    have h2A : 0 ≤ (2 : ℝ) ^ A₀ := Real.rpow_nonneg (by norm_num) _
    calc ‖riemannZeta (1 + x' + 2 * I * t)‖ ≤ C₀ * (2 ^ A₀ * T ^ A₀) := h
      _ ≤ D * T ^ A₀ := by simp only [D]; nlinarith [mul_nonneg h2A hTA₀.le]
  -- Mertens' inequality gives `|ζ(1 + x' + it)|⁴ ≥ x³ / (27 D T^{A₀})` for `x' ≥ x`
  have hlow : ∀ x' : ℝ, x ≤ x' → 1 + x' ≤ σ₂ →
      x ^ 3 / (27 * D * T ^ A₀) ≤ ‖riemannZeta (1 + x' + I * t)‖ ^ 4 := by
    intro x' hxx hle
    have hx' : 0 < x' := hx0.trans_le hxx
    have hm := one_le_norm_zeta_prod hx' t
    have hr : ‖riemannZeta (1 + x')‖ ≤ 3 / x := by
      have h1' := norm_zeta_one_add_le hx'
      have h2' : 1 / x' ≤ 1 / x := one_div_le_one_div_of_le hx0 hxx
      have h3' : 2 ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
      have : 3 / x = 1 / x + 2 / x := by ring
      linarith
    have h2 := hz2 x' hx' hle
    set m := ‖riemannZeta (1 + x' + I * t)‖
    have hm0 : 0 ≤ m ^ 4 := by positivity
    have hbound : 1 ≤ (3 / x) ^ 3 * m ^ 4 * (D * T ^ A₀) := by
      calc (1 : ℝ) ≤ ‖riemannZeta (1 + x')‖ ^ 3 * m ^ 4 * ‖riemannZeta (1 + x' + 2 * I * t)‖ := hm
        _ ≤ (3 / x) ^ 3 * m ^ 4 * (D * T ^ A₀) := by
          gcongr
    rw [div_le_iff₀ (by positivity)]
    have : (3 / x) ^ 3 * m ^ 4 * (D * T ^ A₀) = m ^ 4 * (27 * D * T ^ A₀) / x ^ 3 := by
      field_simp; ring
    rw [this, le_div_iff₀ (by positivity)] at hbound
    linarith
  -- `|ζ(w)|⁴ ≥ x³ / (432 D T^{A₀})`
  have hw : w = 1 + ((w.re - 1 : ℝ) : ℂ) + I * t := by
    apply Complex.ext <;> simp [t]
  have hmain : x ^ 3 / (432 * D * T ^ A₀) ≤ ‖riemannZeta w‖ ^ 4 := by
    have hE : x ^ 3 / (432 * D * T ^ A₀) ≤ x ^ 3 / (27 * D * T ^ A₀) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    rcases le_or_gt x (w.re - 1) with hcase | hcase
    · rw [hw]
      exact hE.trans (hlow _ hcase (by linarith [le_max_left σ₁ 2]))
    · set u : ℂ := 1 + x + I * t
      have hm4 := hlow x le_rfl (by linarith)
      set m := ‖riemannZeta u‖
      -- the mean value theorem on the segment from `w` to `u`
      have hseg : ∀ z ∈ segment ℝ w u, 1 ≤ z.re ∧ z.re ≤ σ₂ ∧ z.im = t := by
        intro z hz
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have hure : u.re = 1 + x := by simp [u]
        have huim : u.im = t := by simp [u]
        simp only [add_re, add_im, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
          zero_mul, sub_zero, add_zero]
        rw [hure, huim]
        refine ⟨by nlinarith, by nlinarith [le_max_left σ₁ 2], ?_⟩
        rw [show a * w.im + b * t = (a + b) * t by simp only [t]; ring, hab, one_mul]
      have hmvt : ‖riemannZeta u - riemannZeta w‖ ≤ C₁ * T ^ A₁ * ‖u - w‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => ?_) (fun z hz => ?_)
          (convex_segment w u) (left_mem_segment ℝ w u) (right_mem_segment ℝ w u)
        · obtain ⟨-, -, hzim⟩ := hseg z hz
          refine differentiableAt_riemannZeta fun h => ?_
          rw [h] at hzim
          have ht0 : t = 0 := by simpa using hzim.symm
          have : T = 0 := by simp only [T, ht0, abs_zero]
          linarith
        · obtain ⟨hz1, hz2', hzim⟩ := hseg z hz
          have := hd z hz1 hz2' (by rw [hzim]; exact hT)
          rwa [hzim] at this
      have hdist : ‖u - w‖ ≤ x := by
        have : u - w = ((1 + x - w.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [u, t]
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      set δ := x * C₁ * T ^ A₁
      have hδ : 0 ≤ δ := by positivity
      have hdiff : m - δ ≤ ‖riemannZeta w‖ := by
        have := norm_sub_norm_le (riemannZeta u) (riemannZeta w)
        have h2 : C₁ * T ^ A₁ * ‖u - w‖ ≤ δ := by
          calc C₁ * T ^ A₁ * ‖u - w‖ ≤ C₁ * T ^ A₁ * x :=
                mul_le_mul_of_nonneg_left hdist (by positivity)
            _ = δ := by simp only [δ]; ring
        linarith
      -- `m ≥ 2δ`
      have hpow : (T ^ A₁) ^ 4 * T ^ A₀ = T ^ B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
        simp only [B]; ring_nf
      have h2δ : (2 * δ) ^ 4 ≤ x ^ 3 / (27 * D * T ^ A₀) := by
        rw [le_div_iff₀ (by positivity)]
        have hK' : 432 * D * C₁ ^ 4 ≤ K := by simp only [K]; linarith
        have : (2 * δ) ^ 4 * (27 * D * T ^ A₀) = x ^ 3 * (432 * D * C₁ ^ 4 * (x * T ^ B)) := by
          simp only [δ]; rw [← hpow]; ring
        rw [this]
        have hxT : 0 ≤ x * T ^ B := by positivity
        have : 432 * D * C₁ ^ 4 * (x * T ^ B) ≤ 1 := by
          calc 432 * D * C₁ ^ 4 * (x * T ^ B) ≤ K * (x * T ^ B) :=
                mul_le_mul_of_nonneg_right hK' hxT
            _ = 1 := by rw [← hxK]; ring
        have hx3 : 0 ≤ x ^ 3 := by positivity
        nlinarith
      have hm2 : 2 * δ ≤ m :=
        (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1
          (h2δ.trans hm4)
      have hhalf : m / 2 ≤ ‖riemannZeta w‖ := by linarith
      have h16 : (m / 2) ^ 4 ≤ ‖riemannZeta w‖ ^ 4 :=
        pow_le_pow_left₀ (by positivity) hhalf 4
      calc x ^ 3 / (432 * D * T ^ A₀) = x ^ 3 / (27 * D * T ^ A₀) / 16 := by
            field_simp; ring
        _ ≤ m ^ 4 / 16 := by linarith
        _ = (m / 2) ^ 4 := by ring
        _ ≤ ‖riemannZeta w‖ ^ 4 := h16
  -- conclusion
  have hz0 : 0 < ‖riemannZeta w‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_le_re h1)
  have hC : 1 ≤ 432 * D * K ^ 3 * T ^ (A₀ + 3 * B) := by
    have h1' : 1 ≤ 432 * D * K ^ 3 := by
      have : 1 ≤ K ^ 3 := one_le_pow₀ hK
      nlinarith
    exact one_le_mul_of_one_le_of_one_le h1' (Real.one_le_rpow (by linarith) (by positivity))
  rw [norm_inv]
  refine inv_le_of_inv_le_pow_four hz0 hC (hmain.trans' (le_of_eq ?_))
  have hx3 : x ^ 3 = 1 / (K ^ 3 * (T ^ B) ^ 3) := by simp only [x]; field_simp
  have hpow3 : (T ^ B) ^ 3 * T ^ A₀ = T ^ (A₀ + 3 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    ring_nf
  rw [hx3, ← hpow3]
  field_simp

end MetaMathlibExt
