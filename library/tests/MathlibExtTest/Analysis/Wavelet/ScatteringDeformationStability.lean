/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Wavelet.ScatteringDeformationStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.Wavelet.Scattering1D MathlibExt.Analysis.Wavelet.ScatteringCascade
open MathlibExt.Analysis.Wavelet.ScatteringWanted

private noncomputable def mixed (ψ : ℝ → ℂ) (J : ℤ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
    ∫⁻ x, ‖propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

private noncomputable def diffNorm (ψ φ : ℝ → ℂ) (J : ℤ) (f : ℝ → ℂ) (τ : ℝ → ℝ) : ℝ≥0∞ :=
  (∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
    ∫⁻ x, ‖windowedScattering ψ φ J p.2 (fun y => f (y - τ y)) x -
      windowedScattering ψ φ J p.2 f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

-- For translations the derivative and curvature terms vanish, with one constant for all shifts.
example {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) :
    ∃ C : ℝ≥0, ∀ (f : ℝ → ℂ), MemLp f 2 volume → (∀ x, (f x).im = 0) → mixed ψ J f < ∞ →
      ∀ c : ℝ, diffNorm ψ φ J f (fun _ => c) ≤
        C * mixed ψ J f * ENNReal.ofReal (2 ^ (-J) * |c|) := by
  obtain ⟨C, hC⟩ := windowedScattering_lipschitz_deformation hψ J
  refine ⟨C, fun f hf hr hm c => ?_⟩
  have h := hC f hf hr hm (fun _ => c) contDiff_const (by simp) ⟨|c|, fun _ => le_rfl⟩
    ⟨0, fun x => by simp [iteratedDeriv_succ]⟩
  simpa [diffNorm, mixed, iteratedDeriv_succ] using h

-- A nonconstant displacement can reach the derivative threshold and still give finite error.
example {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hr : ∀ x, (f x).im = 0) (hm : mixed ψ J f < ∞) :
    diffNorm ψ φ J f (fun x => Real.sin x / 2) < ∞ := by
  let τ (x : ℝ) := Real.sin x / 2
  have h₁ : deriv τ = fun x => Real.cos x / 2 :=
    funext fun x => ((Real.hasDerivAt_sin x).div_const 2).deriv
  have h₂ (x : ℝ) : iteratedDeriv 2 τ x = -Real.sin x / 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h₁]
    exact ((Real.hasDerivAt_cos x).div_const 2).deriv
  obtain ⟨C, hC⟩ := windowedScattering_lipschitz_deformation hψ J
  have h := hC f hf hr hm τ (by dsimp [τ]; fun_prop)
    (fun x => by
      rw [h₁, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr; exact Real.abs_cos_le_one x)
    ⟨1 / 2, fun x => by
      change |Real.sin x / 2| ≤ 1 / 2
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr; exact Real.abs_sin_le_one x⟩
    ⟨1 / 2, fun x => by
      rw [h₂, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr; exact Real.abs_sin_le_one x⟩
  exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hm)
    ENNReal.ofReal_lt_top)
