/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.NormalizedThetaTruncatedLog

open Complex Matrix

variable {g : ℕ}

-- On Siegel's fundamental domain: Gaudron and Rémond's `f_X` is a continuous function on the
-- torus `(ℝ^g / ℤ^g)² = (ℝ / ℤ)^{g + g}`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) (X : ℝ) :
    ∃ f : UnitAddTorus (Fin (g + g)) → ℝ, Continuous f ∧ ∀ x : Fin (g + g) → ℝ,
      f (fun k ↦ (x k : UnitAddCircle)) =
        Real.log (max (Real.exp (-X)) ‖Siegel.normalizedTheta τ
          (τ *ᵥ (ofReal ∘ fun i ↦ x (Fin.castAdd g i)) + ofReal ∘ fun i ↦ x (Fin.natAdd g i))‖) :=
  Siegel.exists_continuous_truncLog_normalizedTheta_torus hτ.1 X

-- The two forms of the truncation agree where `F_τ` does not vanish:
-- `log max(e^{-X}, t) = max(-X, log t)` for `t > 0`.
example (X t : ℝ) (ht : 0 < t) : Real.log (max (Real.exp (-X)) t) = max (-X) (Real.log t) := by
  rcases le_total (Real.exp (-X)) t with h | h
  · rw [max_eq_right h, max_eq_right]
    rw [← Real.log_exp (-X)]
    exact Real.log_le_log (Real.exp_pos _) h
  · rw [max_eq_left h, Real.log_exp, max_eq_left]
    rw [← Real.log_exp (-X)]
    exact Real.log_le_log ht h

-- At a zero of `F_τ` the truncation is `-X`.
example (X : ℝ) : Real.log (max (Real.exp (-X)) ‖(0 : ℂ)‖) = -X := by
  rw [norm_zero, max_eq_left (Real.exp_pos _).le, Real.log_exp]

-- The torus value is the same at lattice translates, as the function lives on the torus.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (X : ℝ)
    (x : Fin (g + g) → ℝ) (m : Fin (g + g) → ℤ) :
    Real.log (max (Real.exp (-X)) ‖Siegel.normalizedTheta τ
        (τ *ᵥ (ofReal ∘ fun i ↦ (x + fun k ↦ (m k : ℝ)) (Fin.castAdd g i)) +
          ofReal ∘ fun i ↦ (x + fun k ↦ (m k : ℝ)) (Fin.natAdd g i))‖) =
      Real.log (max (Real.exp (-X)) ‖Siegel.normalizedTheta τ
        (τ *ᵥ (ofReal ∘ fun i ↦ x (Fin.castAdd g i)) + ofReal ∘ fun i ↦ x (Fin.natAdd g i))‖) := by
  obtain ⟨f, -, hf⟩ := Siegel.exists_continuous_truncLog_normalizedTheta_torus hτ X
  rw [← hf, ← hf]
  congr 1
  funext k
  simp

#print axioms Siegel.exists_continuous_truncLog_normalizedTheta_torus
