/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.SelfPlayMirrorDescent
import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Tactic

/-!
# Tests for self-play mirror descent in the regularized preference game

* With the largest step covered, `η = 4 α / (D² + 4 α²)`, the divergence from the equilibrium
  is multiplied by at most `D² / (D² + 4 α²)` at every step.
* The equilibrium is a fixed point of the update: a run started at the equilibrium stays there.
* Three responses that beat each other cyclically, any reference policy, `α = 1/2` and `η = 1`:
  the divergence from the equilibrium is at least halved at every step.
-/

open MeasureTheory InformationTheory Cslib.MachineLearning.PreferenceGame

namespace CSLibExtTest.MachineLearning.PreferenceGames.SelfPlayMirrorDescent

section General

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **The largest step covered.** With `η = 4 α / (D² + 4 α²)`, every step multiplies the
divergence from the equilibrium by at most `D² / (D² + 4 α²)`. -/
example {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) {D : ℝ}
    (hD : ∀ y y', |P y y' - 1 / 2| ≤ D / 2)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {α η : ℝ} (hα : 0 < α)
    (hηdef : η = 4 * α / (D ^ 2 + 4 * α ^ 2))
    {πstar : PMF Y} (hstar : bestResponse P μ α πstar = πstar) (π : ℕ → PMF Y)
    (hπ0 : ∀ y, π 0 y ≠ 0)
    (hstep : ∀ t y, (π (t + 1) y).toReal =
      (μ y).toReal ^ (α * η) * (π t y).toReal ^ (1 - α * η) *
        Real.exp (η * preferenceAgainst P (π t) y) / ∑ y', (μ y').toReal ^ (α * η) *
          (π t y').toReal ^ (1 - α * η) * Real.exp (η * preferenceAgainst P (π t) y'))
    (t : ℕ) :
    (klDiv πstar.toMeasure (π t).toMeasure).toReal ≤
      (D ^ 2 / (D ^ 2 + 4 * α ^ 2)) ^ t * (klDiv πstar.toMeasure (π 0).toMeasure).toReal := by
  have h1 : 0 < D ^ 2 + 4 * α ^ 2 := by positivity
  have hη : 0 ≤ η := by rw [hηdef]; positivity
  have hηα : η * (D ^ 2 + 4 * α ^ 2) ≤ 4 * α := by rw [hηdef, div_mul_cancel₀ _ h1.ne']
  have h := ((klDiv_self_play_mirror_descent_le hP hD hμ hα hη hηα hstar π hπ0 hstep).2 t).2
  have e : 1 - α * η = D ^ 2 / (D ^ 2 + 4 * α ^ 2) := by
    rw [hηdef]
    field_simp
    ring
  rwa [e] at h

/-- **The equilibrium is a fixed point of the update.** A run of self-play mirror descent started
at the equilibrium stays at the equilibrium. -/
example {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) {D : ℝ}
    (hD : ∀ y y', |P y y' - 1 / 2| ≤ D / 2)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    (hηα : η * (D ^ 2 + 4 * α ^ 2) ≤ 4 * α) {πstar : PMF Y}
    (hstar : bestResponse P μ α πstar = πstar) (π : ℕ → PMF Y) (h0 : π 0 = πstar)
    (hstep : ∀ t y, (π (t + 1) y).toReal =
      (μ y).toReal ^ (α * η) * (π t y).toReal ^ (1 - α * η) *
        Real.exp (η * preferenceAgainst P (π t) y) / ∑ y', (μ y').toReal ^ (α * η) *
          (π t y').toReal ^ (1 - α * η) * Real.exp (η * preferenceAgainst P (π t) y'))
    (t : ℕ) : π t = πstar := by
  have hπ0 : ∀ y, π 0 y ≠ 0 := fun y => by
    rw [h0, ← hstar]
    exact bestResponse_ne_zero P hμ α πstar y
  obtain ⟨hpos, hkl⟩ := klDiv_self_play_mirror_descent_le hP hD hμ hα hη hηα hstar π hπ0 hstep
  have h := (hkl t).2
  rw [h0, klDiv_self, ENNReal.toReal_zero, mul_zero] at h
  have hz : (klDiv πstar.toMeasure (π t).toMeasure).toReal = 0 :=
    le_antisymm h ENNReal.toReal_nonneg
  have hfin : klDiv πstar.toMeasure (π t).toMeasure ≠ ⊤ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous fun y h => absurd h (hpos t y).ne')
      Integrable.of_finite
  rcases (ENNReal.toReal_eq_zero_iff _).1 hz with h' | h'
  · exact (PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h')).symm
  · exact absurd h' hfin

end General

/-! ### Three responses that beat each other cyclically -/

/-- The cyclic preference on three responses: `i` beats `i + 1`, and ties with itself. -/
noncomputable def cyclic (i j : Fin 3) : ℝ := if i = j then 1 / 2 else if j = i + 1 then 1 else 0

theorem cyclic_swap (i j : Fin 3) : cyclic i j + cyclic j i = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [cyclic]

theorem abs_cyclic_sub_le (i j : Fin 3) : |cyclic i j - 1 / 2| ≤ 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [cyclic, abs_le]

/-- **A cyclic game.** For three responses that beat each other cyclically, any reference policy
charging every response, `α = 1/2` and the step `η = 1`, the update reads
`π_{t+1}(y) ∝ √(μ(y) π_t(y)) exp (𝒫(y ≻ π_t))`, and the divergence from the equilibrium is at
least halved at every step. -/
example (μ : PMF (Fin 3)) (hμ : ∀ y, μ y ≠ 0) (π : ℕ → PMF (Fin 3)) (hπ0 : ∀ y, π 0 y ≠ 0)
    (hstep : ∀ t y, (π (t + 1) y).toReal =
      (μ y).toReal ^ (1 / 2 : ℝ) * (π t y).toReal ^ (1 / 2 : ℝ) *
        Real.exp (preferenceAgainst cyclic (π t) y) / ∑ y', (μ y').toReal ^ (1 / 2 : ℝ) *
          (π t y').toReal ^ (1 / 2 : ℝ) * Real.exp (preferenceAgainst cyclic (π t) y')) :
    ∃ πstar : PMF (Fin 3), bestResponse cyclic μ (1 / 2) πstar = πstar ∧ ∀ t,
      (klDiv πstar.toMeasure (π t).toMeasure).toReal ≤
        (1 / 2) ^ t * (klDiv πstar.toMeasure (π 0).toMeasure).toReal := by
  obtain ⟨πstar, -, -, hfix, -⟩ :=
    exists_nashEquilibrium cyclic_swap hμ (by norm_num : (0 : ℝ) < 1 / 2)
  have e1 : (1 / 2 : ℝ) * 1 = 1 / 2 := by norm_num
  have e2 : (1 : ℝ) - 1 / 2 * 1 = 1 / 2 := by norm_num
  have e3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hstep' : ∀ t y, (π (t + 1) y).toReal =
      (μ y).toReal ^ ((1 / 2 : ℝ) * 1) * (π t y).toReal ^ (1 - (1 / 2 : ℝ) * 1) *
        Real.exp (1 * preferenceAgainst cyclic (π t) y) / ∑ y', (μ y').toReal ^ ((1 / 2 : ℝ) * 1) *
          (π t y').toReal ^ (1 - (1 / 2 : ℝ) * 1) *
            Real.exp (1 * preferenceAgainst cyclic (π t) y') := by
    simp only [e1, e3, one_mul]
    exact hstep
  have h := klDiv_self_play_mirror_descent_le cyclic_swap abs_cyclic_sub_le hμ
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one (by norm_num) hfix π hπ0 hstep'
  refine ⟨πstar, hfix, fun t => ?_⟩
  have ht := (h.2 t).2
  rwa [e2] at ht

end CSLibExtTest.MachineLearning.PreferenceGames.SelfPlayMirrorDescent
