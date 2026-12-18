/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.SymmetricTwoStateDecay
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Tests for the symmetric two-state decay model -/

open Matrix Complex WantedExt.Physics

/-! ### The amplitudes solve the equation -/

-- The amplitudes that `symmetricTwoState_amplitudes` computes satisfy its hypotheses, for every
-- `κ`, `M` and `Δ`: the hypotheses can hold.
example (κ M Δ : ℂ) :
    let c : ℝ → Fin 2 → ℂ := fun t =>
      ![(cexp (κ * (M + Δ) * t) + cexp (κ * (M - Δ) * t)) / 2,
        (cexp (κ * (M + Δ) * t) - cexp (κ * (M - Δ) * t)) / 2]
    (∀ t : ℝ, HasDerivAt c (κ • (!![M, Δ; Δ, M] *ᵥ c t)) t) ∧ c 0 = ![1, 0] := by
  intro c
  refine ⟨fun t => ?_, ?_⟩
  · have he (a : ℂ) : HasDerivAt (fun s : ℝ => cexp (a * s)) (cexp (a * t) * a) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul a).comp_ofReal.cexp
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · show HasDerivAt (fun s => c s 0) _ t
      have hf : (fun s => c s 0) =
          fun s : ℝ => (cexp (κ * (M + Δ) * s) + cexp (κ * (M - Δ) * s)) / 2 := rfl
      rw [hf]
      convert ((he (κ * (M + Δ))).add (he (κ * (M - Δ)))).div_const 2 using 1
      simp [c]
      ring
    · show HasDerivAt (fun s => c s 1) _ t
      have hf : (fun s => c s 1) =
          fun s : ℝ => (cexp (κ * (M + Δ) * s) - cexp (κ * (M - Δ) * s)) / 2 := rfl
      rw [hf]
      convert ((he (κ * (M + Δ))).sub (he (κ * (M - Δ)))).div_const 2 using 1
      simp [c]
      ring
  · ext i
    fin_cases i <;> simp [c]

/-! ### Without mixing the second amplitude vanishes -/

-- With `Δ = 0`, so that both eigenvalues are `E - (i / 2) ħ Γ`, the first squared amplitude is
-- the survival weight `exp (-Γ t)` and the second is zero.
example {hbar : ℝ} (hh : 0 < hbar) {E G : ℝ} (c : ℝ → Fin 2 → ℂ)
    (hc : ∀ t : ℝ, HasDerivAt c (-(I / ↑hbar) •
      (!![↑E - I / 2 * ↑hbar * ↑G, 0; 0, ↑E - I / 2 * ↑hbar * ↑G] *ᵥ c t)) t)
    (h0 : c 0 = ![1, 0]) (t : ℝ) :
    ‖c t 0‖ ^ 2 = Real.exp (-G * t) ∧ ‖c t 1‖ ^ 2 = 0 := by
  obtain ⟨h₁, h₂⟩ := symmetricTwoState_decay_amplitudes hh (Ep := E) (Em := E) (Gp := G) (Gm := G)
    (by ring) (by ring) c hc h0 t
  have he : Real.exp (-(G + G) * t / 2) = Real.exp (-G * t) := by ring_nf
  simp only [sub_self, zero_mul, zero_div, Real.cos_zero, mul_one, he] at h₁ h₂
  exact ⟨by rw [h₁]; ring, by rw [h₂]; ring⟩
