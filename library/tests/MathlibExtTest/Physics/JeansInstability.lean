/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.JeansInstability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Jeans instability of a uniform self-gravitating medium

With unit gravitational constant, background density and sound speed, the wavevectors of norm
`4` and `3` lie strictly above and below the Jeans wavenumber `√(4π)`. These instances exercise
the dispersion criterion in both directions, the stable frequencies with their periodic
constant-magnitude modes, the growing mode with its amplitude formulas, the wavelength
comparison on both sides, and the Jeans length and mass values.

Source: MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, lecture notes, Section 1.12,
“Stability: Jeans mass and spiral structure”, Eqs. (1.174)–(1.186), for the perturbation equations,
the scalar dispersion relation and the length and mass convention; the notes do not construct the
vector amplitudes for the converse direction.
https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/
-/

namespace MathlibExtTest.Physics.JeansInstability

/-- A stable wavevector of norm `4`, above the Jeans wavenumber. -/
private noncomputable def kStable : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 4

/-- An unstable wavevector of norm `3`, below the Jeans wavenumber. -/
private noncomputable def kUnstable : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 3

private theorem norm_kStable : ‖kStable‖ = 4 := by
  change ‖EuclideanSpace.single (0 : Fin 3) (4 : ℝ)‖ = 4
  rw [show EuclideanSpace.single (0 : Fin 3) (4 : ℝ) = PiLp.single 2 0 4 from rfl,
    PiLp.norm_single, Real.norm_eq_abs]
  norm_num

private theorem norm_kUnstable : ‖kUnstable‖ = 3 := by
  change ‖EuclideanSpace.single (0 : Fin 3) (3 : ℝ)‖ = 3
  rw [show EuclideanSpace.single (0 : Fin 3) (3 : ℝ) = PiLp.single 2 0 3 from rfl,
    PiLp.norm_single, Real.norm_eq_abs]
  norm_num

private theorem kStable_ne : kStable ≠ 0 := by
  intro h
  have h4 := norm_kStable
  rw [h] at h4
  simp at h4

private theorem kUnstable_ne : kUnstable ≠ 0 := by
  intro h
  have h3 := norm_kUnstable
  rw [h] at h3
  simp at h3

/-- The stable wavevector lies above the Jeans wavenumber. -/
private theorem kStable_above : Real.sqrt (4 * Real.pi * 1 * 1) / 1 < ‖kStable‖ := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  rw [norm_kStable, show (4 * Real.pi * 1 * 1 : ℝ) = 4 * Real.pi by ring, div_one,
    Real.sqrt_lt' h4]
  linarith [Real.pi_lt_four]

/-- The unstable wavevector lies below the Jeans wavenumber. -/
private theorem kUnstable_below : ‖kUnstable‖ < Real.sqrt (4 * Real.pi * 1 * 1) / 1 := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  rw [norm_kUnstable, show (4 * Real.pi * 1 * 1 : ℝ) = 4 * Real.pi by ring, div_one,
    Real.lt_sqrt h3]
  linarith [Real.pi_gt_three]

/-- The stable frequencies and the positivity of the oscillation rate. -/
private theorem stable_growth_rates :
    0 < Real.sqrt (1 ^ 2 * ‖kStable‖ ^ 2 - 4 * Real.pi * 1 * 1) ∧
    ∀ ω' : ℂ, (∃ (V : Fin 3 → ℂ) (P : ℂ),
        WantedExt.Physics.JeansPlaneWaveSolves 1 1 1 kStable ω' 1 V P) ↔
        ω' = ((Real.sqrt (1 ^ 2 * ‖kStable‖ ^ 2 - 4 * Real.pi * 1 * 1) : ℝ) : ℂ) ∨
        ω' = -(((Real.sqrt (1 ^ 2 * ‖kStable‖ ^ 2 - 4 * Real.pi * 1 * 1) : ℝ)) : ℂ) := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kStable kStable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  obtain ⟨hΩ, hfreq, hper⟩ := h3 kStable_above
  exact ⟨hΩ, hfreq⟩

/-- The stable density mode is periodic with constant magnitude. -/
private theorem stable_periodic :
    Function.Periodic
      (fun t : ℝ => (1 : ℂ) * WantedExt.Physics.jeansPlaneWave kStable
        (((Real.sqrt (1 ^ 2 * ‖kStable‖ ^ 2 - 4 * Real.pi * 1 * 1) : ℝ)) : ℂ) t kStable)
      (2 * Real.pi / Real.sqrt (1 ^ 2 * ‖kStable‖ ^ 2 - 4 * Real.pi * 1 * 1)) ∧
    ∀ t : ℝ, ‖(1 : ℂ) * WantedExt.Physics.jeansPlaneWave kStable
        (((Real.sqrt (1 ^ 2 * ‖kStable‖ ^ 2 - 4 * Real.pi * 1 * 1) : ℝ)) : ℂ) t kStable‖ =
      ‖(1 : ℂ)‖ := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kStable kStable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  obtain ⟨hΩ, hfreq, hper⟩ := h3 kStable_above
  exact hper _ (Or.inl rfl) kStable

/-- The zero frequency does not solve the stable instance. -/
private theorem stable_zero_does_not_solve :
    ¬ ∃ (V : Fin 3 → ℂ) (P : ℂ),
      WantedExt.Physics.JeansPlaneWaveSolves 1 1 1 kStable 0 1 V P := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kStable kStable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  rw [h1]
  intro hcon
  rw [norm_kStable] at hcon
  simp only [zero_pow two_ne_zero] at hcon
  have hX : (0 : ℝ) = 1 ^ 2 * 4 ^ 2 - 4 * Real.pi * 1 * 1 := by
    exact_mod_cast hcon
  linarith [hX, Real.pi_lt_four]

/-- The stable wavelength does not exceed the Jeans length. -/
private theorem stable_wavelength_short :
    ¬ (2 * Real.pi / (Real.sqrt (4 * Real.pi * 1 * 1) / 1) < 2 * Real.pi / ‖kStable‖) := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kStable kStable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  apply mt h6.mp
  exact not_lt.mpr (le_of_lt kStable_above)

/-- The unstable instance admits a growing mode with the stated magnitude. -/
private theorem unstable_has_growing_mode :
    ∃ (γ : ℝ) (_ : 0 < γ) (V : Fin 3 → ℂ) (P : ℂ),
      WantedExt.Physics.JeansPlaneWaveSolves 1 1 1 kUnstable (Complex.I * (γ : ℂ)) 1 V P ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        WantedExt.Physics.jeansPlaneWave kUnstable (Complex.I * (γ : ℂ)) t x =
          WantedExt.Physics.jeansPlaneWave kUnstable (Complex.I * (γ : ℂ)) 0 x *
            (Real.exp (γ * t) : ℂ)) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        ‖(1 : ℂ) * WantedExt.Physics.jeansPlaneWave kUnstable (Complex.I * (γ : ℂ)) t x‖ =
          ‖(1 : ℂ)‖ * Real.exp (γ * t)) := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kUnstable kUnstable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  obtain ⟨hγ, V, P, hsol, hgrow, hnorm⟩ := h4 kUnstable_below
  exact ⟨_, hγ, V, P, hsol, hgrow, hnorm⟩

/-- The growing mode determines the potential and velocity amplitudes. -/
private theorem unstable_amplitudes :
    ∃ (γ : ℝ) (_ : 0 < γ) (V : Fin 3 → ℂ) (P : ℂ),
      WantedExt.Physics.JeansPlaneWaveSolves 1 1 1 kUnstable (Complex.I * (γ : ℂ)) 1 V P ∧
      P = -((4 * Real.pi * 1 : ℝ) : ℂ) * 1 / ((‖kUnstable‖ ^ 2 : ℝ) : ℂ) ∧
      ∀ j : Fin 3, V j =
        ((Complex.I * (γ : ℂ)) * 1 / ((1 * ‖kUnstable‖ ^ 2 : ℝ) : ℂ)) *
          (kUnstable j : ℂ) := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kUnstable kUnstable_ne
    (Complex.I * ((Real.sqrt (4 * Real.pi * 1 * 1 - 1 ^ 2 * ‖kUnstable‖ ^ 2) : ℝ) : ℂ))
    1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  obtain ⟨hγ, V, P, hsol, hgrow, hnorm⟩ := h4 kUnstable_below
  obtain ⟨hPform, hVform⟩ := h2 V P hsol
  have hω : Complex.I *
      ((Real.sqrt (4 * Real.pi * 1 * 1 - 1 ^ 2 * ‖kUnstable‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast ne_of_gt hγ
  have hV := hVform hω
  exact ⟨_, hγ, V, P, hsol, hPform, hV⟩

/-- The unstable wavelength exceeds the Jeans length. -/
private theorem unstable_wavelength_exceeds :
    2 * Real.pi / (Real.sqrt (4 * Real.pi * 1 * 1) / 1) < 2 * Real.pi / ‖kUnstable‖ := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kUnstable kUnstable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  rw [h6]
  exact kUnstable_below

/-- The Jeans length at unit parameters equals `√π`. -/
private theorem jeans_length_value :
    2 * Real.pi / (Real.sqrt (4 * Real.pi * 1 * 1) / 1) = Real.sqrt Real.pi := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kStable kStable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  rw [show (Real.pi * 1 ^ 2 / (1 * 1) : ℝ) = Real.pi by ring] at h5
  exact h5

/-- The Jeans mass at unit parameters in terms of `π ^ (3/2)`. -/
private theorem jeans_mass_value :
    (4 / 3 : ℝ) * Real.pi * 1 * (Real.sqrt Real.pi) ^ 3 =
      (4 / 3 : ℝ) * Real.pi * 1 * Real.pi ^ (3 / 2 : ℝ) := by
  have hmain := WantedExt.Physics.jeans_instability (1 : ℝ) (1 : ℝ) (1 : ℝ) zero_lt_one
    zero_lt_one zero_lt_one kStable kStable_ne 0 1 one_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmain
  have hLJ : 2 * Real.pi / (Real.sqrt (4 * Real.pi * 1 * 1) / 1) = Real.sqrt Real.pi :=
    jeans_length_value
  rw [hLJ] at h7
  rw [show (Real.pi * 1 ^ 2 / (1 * 1) : ℝ) = Real.pi by ring] at h7
  exact h7

end MathlibExtTest.Physics.JeansInstability
