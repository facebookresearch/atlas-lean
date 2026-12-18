/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rapid decay of Mellin transforms in vertical strips

Let `φ : ℝ → ℂ` and, for `σ : ℝ`, `h_σ(u) = e^{-σu} φ(e^{-u})`, so that the Mellin transform of
`φ` at `s = σ + it` is the Fourier transform of `h_σ` at `t/(2π)` (Mathlib's `mellin_eq_fourier`).
If every `h_σ` is smooth and its derivatives of each order `j` are bounded by `C (1 + u²)⁻¹`
uniformly for `σ` in each compact interval, then `|t|^k |∫₀^∞ φ(x) x^{s-1} dx|` is bounded by
`π C` on `Re s ∈ [σ₁, σ₂]`, for every `k`: the Mellin transform of `φ` decays rapidly in every
vertical strip (`MetaMathlibExt.OesterleFundamentalIdentity.RapidDecayInStrips`). The proof
writes `(2πiξ)^k` times the Fourier transform of `h_σ` as the Fourier transform of its `k`-th
derivative (`Real.fourier_iteratedDeriv`) and bounds that by the integral of its norm.

* `MetaMathlibExt.rapidDecayInStrips_mellin_of_iteratedDeriv_le`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Set MeasureTheory
open scoped Real

namespace MetaMathlibExt

open OesterleFundamentalIdentity

-- `|t|^k |∫ h| ≤ ∫ |h^{(k)}|` at `ξ = t/(2π)`, for a smooth `h` with integrable derivatives.
private lemma norm_fourier_mul_abs_pow_le {h : ℝ → ℂ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hint : ∀ j : ℕ, Integrable (iteratedDeriv j h)) (k : ℕ) (t : ℝ) :
    ‖FourierTransform.fourier h (t / (2 * π))‖ * |t| ^ k ≤ ∫ u, ‖iteratedDeriv k h u‖ := by
  have hF := Real.fourier_iteratedDeriv (N := ⊤) (n := k) hh (fun j _ ↦ hint j) le_top
  have hk := congrFun hF (t / (2 * π))
  refine le_trans (le_of_eq ?_) ((Real.norm_fourier_le_integral_norm _ (t / (2 * π))).trans_eq rfl)
  rw [hk, norm_smul, norm_pow]
  have hnorm : ‖2 * (π : ℂ) * I * ((t / (2 * π) : ℝ) : ℂ)‖ = |t| := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp only [norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    field_simp
  rw [hnorm]
  ring

-- **Rapid decay of a Mellin transform in vertical strips.** If, for every `σ`,
-- `h_σ(u) = e^{-σu} φ(e^{-u})` is smooth, and for every order `j` and compact interval
-- `[σ₁, σ₂]` there is `C` with `‖h_σ^{(j)}(u)‖ ≤ C (1 + u²)⁻¹` for all `u` and `σ ∈ [σ₁, σ₂]`, then
-- the Mellin transform of `φ` decays rapidly in every vertical strip.
theorem rapidDecayInStrips_mellin_of_iteratedDeriv_le (φ : ℝ → ℂ)
    (hφ : ∀ σ : ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun u : ℝ ↦ Real.exp (-σ * u) • φ (Real.exp (-u)))
    (hdec : ∀ (j : ℕ) (σ₁ σ₂ : ℝ), ∃ C : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ u : ℝ,
      ‖iteratedDeriv j (fun u : ℝ ↦ Real.exp (-σ * u) • φ (Real.exp (-u))) u‖ ≤
        C * (1 + u ^ 2)⁻¹) :
    RapidDecayInStrips (mellin φ) Set.univ := by
  intro k σ₁ σ₂ _
  obtain ⟨C, hC⟩ := hdec k σ₁ σ₂
  refine ⟨C * π, 0, fun σ hσ t _ ↦ ?_⟩
  set h : ℝ → ℂ := fun u : ℝ ↦ Real.exp (-σ * u) • φ (Real.exp (-u)) with hh_def
  -- every derivative of `h` is integrable
  have hint : ∀ j : ℕ, Integrable (iteratedDeriv j h) := by
    intro j
    obtain ⟨C', hC'⟩ := hdec j σ σ
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C')
      ((hφ σ).continuous_iteratedDeriv j (by exact_mod_cast le_top)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ hC' σ ⟨le_rfl, le_rfl⟩ u)
  have hmel : mellin φ ((σ : ℂ) + t * I) = FourierTransform.fourier h (t / (2 * π)) := by
    rw [mellin_eq_fourier]
    simp [hh_def]
  rw [hmel]
  refine (norm_fourier_mul_abs_pow_le (hφ σ) hint k t).trans ?_
  calc ∫ u, ‖iteratedDeriv k h u‖
      ≤ ∫ u, C * (1 + u ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_inv_one_add_sq.const_mul C) (Filter.Eventually.of_forall fun u ↦ ?_)
        exact hC σ hσ u
    _ = C * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

end MetaMathlibExt
