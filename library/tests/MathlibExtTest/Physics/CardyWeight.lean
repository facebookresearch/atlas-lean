/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.CardyWeight

/-!
# Tests for the Cardy weight and its transforms

Exercises both transforms with positive parameters, the quadratic bound and positivity at
positive arguments, the zero value, and weighted masses of nonzero decaying real and complex
functions at central charge 49.

Source: Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1
(November 2026), §2.4, equations (2.11)–(2.13), p. 11, an unrefereed preprint,
https://hexagonmath.org/pdf/2611.00174v1#page=11.
-/

open MeasureTheory WantedExt.Physics

namespace MathlibExtTest.Physics.CardyWeight

example :
    IntegrableOn (fun t => cardyKernel 3 t * Real.exp (-2 * Real.pi * 2 * t)) (Set.Ioi 0) ∧
    2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
      cardyKernel 3 t * Real.exp (-2 * Real.pi * 2 * t)) =
        (1 / 2 : ℝ) * Real.exp (3 * Real.pi) := by
  have h := (cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).1
    3 2 (by norm_num) (by norm_num)
  have he : 2 * Real.pi * 3 / 2 = 3 * Real.pi := by ring
  exact ⟨h.1, by simpa only [inv_eq_one_div, he] using h.2⟩

example :
    IntegrableOn (fun t => cardyDensity 49 t * Real.exp (-2 * Real.pi * 2 * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), cardyDensity 49 t * Real.exp (-2 * Real.pi * 2 * t)) =
      (1 / 2 : ℝ) * Real.exp (4 * Real.pi) * (1 - Real.exp (-Real.pi)) ^ 2 := by
  have h := (cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.1 2 (by norm_num)
  have he : 2 * Real.pi * ((49 - 1) / 12) / 2 = 4 * Real.pi := by ring
  have hn : -2 * Real.pi / 2 = -Real.pi := by ring
  exact ⟨h.1, by simpa only [inv_eq_one_div, he, hn] using h.2⟩

example : 32 * Real.pi ^ 4 ≤ cardyWeight 49 2 := by
  have h := (cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.2.1 2 (by norm_num)
  have he : 8 * Real.pi ^ 4 * 2 ^ 2 = 32 * Real.pi ^ 4 := by ring
  rwa [he] at h

example : cardyWeight 49 0 = 0 :=
  (cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.2.2.1

example : 0 < cardyWeight 49 (1 / 2) :=
  (cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.2.2.2.1 (1 / 2) (by norm_num)

private lemma decay_integrable :
    IntegrableOn (fun t => Real.exp (-4 * Real.pi * t) * cardyWeight 49 t) (Set.Ioi 0) := by
  have h := ((cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.1
    2 (by norm_num)).1.const_mul (2 * Real.pi)⁻¹
  apply h.congr
  filter_upwards [] with t
  dsimp [cardyDensity]
  have he : -2 * Real.pi * 2 * t = -4 * Real.pi * t := by ring
  rw [he]
  field_simp

private lemma decay_integral :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * Real.pi * t) * cardyWeight 49 t) =
      (4 * Real.pi)⁻¹ * Real.exp (4 * Real.pi) * (1 - Real.exp (-Real.pi)) ^ 2 := by
  have h := ((cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.1
    2 (by norm_num)).2
  have he : (fun t => cardyDensity 49 t * Real.exp (-2 * Real.pi * 2 * t)) =
      (fun t => 2 * Real.pi * (Real.exp (-4 * Real.pi * t) * cardyWeight 49 t)) := by
    ext t
    dsimp [cardyDensity]
    rw [show -2 * Real.pi * 2 * t = -4 * Real.pi * t by ring]
    ring
  rw [he, integral_const_mul] at h
  have harg : 2 * Real.pi * ((49 - 1) / 12) / 2 = 4 * Real.pi := by ring
  have hneg : -2 * Real.pi / 2 = -Real.pi := by ring
  rw [harg, hneg] at h
  calc
    _ = (2 * Real.pi)⁻¹ * (2 * Real.pi *
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * Real.pi * t) * cardyWeight 49 t)) := by
      field_simp
    _ = _ := by rw [h]; norm_num; field_simp; ring

example : cardyMass 49 (fun t => Real.exp (-4 * Real.pi * t)) =
    ENNReal.ofReal ((4 * Real.pi)⁻¹ * Real.exp (4 * Real.pi) *
      (1 - Real.exp (-Real.pi)) ^ 2) := by
  have hi : IntegrableOn (fun t => ‖Real.exp (-4 * Real.pi * t)‖ * cardyWeight 49 t)
      (Set.Ioi 0) := by
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using decay_integrable
  rw [(cardyWeight_laplaceTransforms (𝕜 := ℝ) 49 (by norm_num)).2.2.2.2.2 _ hi]
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, decay_integral]

/-- The purely imaginary exponential test function has the predicted weighted mass. -/
private theorem complex_decay_mass :
    cardyMass 49 (fun t => ((Real.exp (-4 * Real.pi * t) : ℝ) : ℂ) * Complex.I) =
    ENNReal.ofReal ((4 * Real.pi)⁻¹ * Real.exp (4 * Real.pi) *
      (1 - Real.exp (-Real.pi)) ^ 2) := by
  have hn (t : ℝ) : ‖((Real.exp (-4 * Real.pi * t) : ℝ) : ℂ) * Complex.I‖ =
      Real.exp (-4 * Real.pi * t) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hi : IntegrableOn (fun t => ‖((Real.exp (-4 * Real.pi * t) : ℝ) : ℂ) * Complex.I‖ *
      cardyWeight 49 t) (Set.Ioi 0) := by
    simpa only [hn] using decay_integrable
  rw [(cardyWeight_laplaceTransforms (𝕜 := ℂ) 49 (by norm_num)).2.2.2.2.2 _ hi]
  simp only [hn, decay_integral]

end MathlibExtTest.Physics.CardyWeight
