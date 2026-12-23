/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsIteratedDerivReflectedAsymptotic

/-!
# Tests for `SelbergClassFunction.iteratedDeriv_reflected_asymptotic`

* The degree of a function with no Gamma factor is `0`, and that of a function with two Gamma
  factors of scaling `1 / 2` is `2`.
* The relative error of the main term tends to `0`, uniformly in the half-plane.
* With no Gamma factor the main term is `0`, so the derivatives of the reflected function vanish.
-/

namespace MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsIteratedDerivReflectedAsymptotic

open MetaMathlibExt

example (F : SelbergClassFunction) (hr : F.r = 0) : F.degree = 0 := by
  have : IsEmpty (Fin F.r) := by rw [hr]; infer_instance
  simp [SelbergClassFunction.degree]

example (F : SelbergClassFunction) (hr : F.r = 2) (h : ∀ j, F.lam j = 1 / 2) : F.degree = 2 := by
  simp [SelbergClassFunction.degree, h, hr]

/-- **The relative error tends to `0`.** -/
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 1 < c) (ε : ℝ)
    (hε : 0 < ε) :
    let M : ℂ → ℂ := fun s ↦
      (F.degree : ℂ) ^ k / ((Real.pi : ℂ) ^ F.r * F.omega) * (F.Q : ℂ) ^ (2 * s - 1) *
        (∏ j, Complex.Gamma ((F.lam j : ℂ) * s + F.mu j) *
          Complex.Gamma ((F.lam j : ℂ) * s + 1 - F.lam j - (starRingEnd ℂ) (F.mu j))) *
        (∏ j, Complex.sin (Real.pi * (-(F.lam j : ℂ) * s + F.lam j + (starRingEnd ℂ) (F.mu j)))) *
        Complex.log s ^ k * F.toFun s
    ∃ τ : ℝ, ∀ s : ℂ, c < s.re → τ ≤ |s.im| →
      ‖iteratedDeriv k (fun w ↦ (starRingEnd ℂ) (F.toFun (1 - (starRingEnd ℂ) w))) s - M s‖ ≤
        ε * ‖M s‖ := by
  intro M
  obtain ⟨τ, C, h⟩ := F.iteratedDeriv_reflected_asymptotic k hk c hc
  refine ⟨max τ (Real.exp (max 1 (C / ε))), fun s hs hs' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hs'
  have hlog : max 1 (C / ε) ≤ ‖Complex.log s‖ := by
    have h3 := h2.trans (Complex.abs_im_le_norm s)
    refine ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h3)).mpr h3).trans ?_
    rw [← Complex.log_re]
    exact Complex.re_le_norm _
  obtain ⟨h4, h5⟩ := max_le_iff.mp hlog
  refine (h s hs h1).trans ((div_le_iff₀ (by linarith)).mpr ?_)
  rw [div_le_iff₀ hε] at h5
  nlinarith [mul_le_mul_of_nonneg_right h5 (norm_nonneg (M s))]

/-- **No Gamma factor.** The main term is `0`, so the theorem says that the derivatives of the
reflected function vanish. -/
example (F : SelbergClassFunction) (hr : F.r = 0) (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 1 < c) :
    ∃ τ : ℝ, ∀ s : ℂ, c < s.re → τ ≤ |s.im| →
      iteratedDeriv k (fun w ↦ (starRingEnd ℂ) (F.toFun (1 - (starRingEnd ℂ) w))) s = 0 := by
  have : IsEmpty (Fin F.r) := by rw [hr]; infer_instance
  have hd : F.degree = 0 := by simp [SelbergClassFunction.degree]
  have hk0 : k ≠ 0 := by omega
  obtain ⟨τ, C, h⟩ := F.iteratedDeriv_reflected_asymptotic k hk c hc
  refine ⟨τ, fun s hs hs' ↦ ?_⟩
  simpa [hd, hk0] using h s hs hs'

end MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsIteratedDerivReflectedAsymptotic
