/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.UnbiasedPrediction

/-!
# Tests for unbiased predictions and downstream swap regret

Ties between equally good actions go to the least action, a strictly better later action wins,
the counts of the best-response events add up to the horizon, perfect forecasts are unbiased for
the zero bias bound and give the best-responding decision maker no positive swap regret, and an
empty transcript has swap regret zero.
-/

open Cslib.MachineLearning.UnbiasedPrediction
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open scoped NNReal

namespace CSLibExtTest.MachineLearning.UnbiasedPrediction

/-- Two actions with the same constant utility. -/
noncomputable def tied : Fin 2 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
  fun _ => AffineMap.const ℝ (Fin 1 → ℝ) (0 : ℝ)

/-- Action `0` has utility `0` and action `1` the first coordinate of the state. -/
noncomputable def coordinate : Fin 2 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
  ![AffineMap.const ℝ (Fin 1 → ℝ) (0 : ℝ), (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap]

-- A tie between the two actions goes to action `0`.
example (y : Fin 1 → ℝ) : bestResponse tied y = 0 := by
  rw [bestResponse_eq]
  exact nonpos_iff_eq_zero.1 (firstArgmax_le_of_eq _ 0 (by simp [tied]))

-- When the first coordinate of the forecast is positive, action `1` is the strict best response.
example (y : Fin 1 → ℝ) (hy : 0 < y 0) : bestResponse coordinate y = 1 := by
  rw [bestResponse_eq]
  have h := le_firstArgmax (fun a => coordinate a y) 1
  by_contra hne
  have h0 : firstArgmax (fun a => coordinate a y) = 0 := by
    revert hne
    generalize firstArgmax (fun a => coordinate a y) = a
    fin_cases a <;> simp
  rw [h0] at h
  simp [coordinate] at h
  linarith

-- The counts of the best-response events of the two actions add up to the horizon.
example (τ : Transcript Unit 1 5) :
    eventCount τ (bestResponseEvent coordinate 0) + eventCount τ (bestResponseEvent coordinate 1) =
      5 := by
  have h := sum_eventCount_bestResponseEvent (X := Unit) coordinate τ
  simpa [Fin.sum_univ_two] using h

-- The best-response event of an action is the indicator of the action being the best response.
example (x : Unit) (y : Fin 1 → ℝ) :
    bestResponseEvent (X := Unit) tied 1 x y = 0 := by
  have h : bestResponse tied y = 0 := by
    rw [bestResponse_eq]
    exact nonpos_iff_eq_zero.1 (firstArgmax_le_of_eq _ 0 (by simp [tied]))
  rw [bestResponseEvent_apply, h]
  simp

-- Perfect forecasts are unbiased for the zero bias bound with respect to every family of events.
theorem isUnbiased_zero_of_forecast_eq_state {X : Type*} {d T : ℕ} (τ : Transcript X d T)
    (h : ∀ t, τ.forecast t = τ.state t) (𝓔 : Set (X → (Fin d → ℝ) → ℝ)) :
    IsUnbiased (fun _ => 0) 𝓔 τ := by
  rw [isUnbiased_iff]
  intro E _ i
  simp [h]

-- On perfect forecasts, a decision maker whose utilities are affine and Lipschitz has no positive
-- swap regret.
example {X : Type*} {d T m : ℕ} [NeZero d] (τ : Transcript X d T)
    (h : ∀ t, τ.forecast t = τ.state t) {L : ℝ≥0} (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hu : ∀ a, LipschitzWith L (u a)) : responseSwapRegret u τ ≤ 0 := by
  have hb := responseSwapRegret_le_of_isUnbiased (U := {u}) (C := Set.univ) convex_univ
    (by simpa using hu) (𝓔 := Set.range (bestResponseEvent u))
    (by simp) (isUnbiased_zero_of_forecast_eq_state τ h _) (fun _ => trivial)
    (fun _ => trivial) u rfl
  simpa using hb

-- On an empty transcript the swap regret is zero.
example {X : Type*} {d m : ℕ} (τ : Transcript X d 0) (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    responseSwapRegret u τ = 0 := by
  rw [responseSwapRegret_eq]
  simp

-- The bias bound of order `√n` applies with the explicit constants.
example {X : Type*} {d T m : ℕ} [NeZero d] {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) {L : ℝ≥0}
    (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hu : ∀ a, LipschitzOnWith L (u a) C)
    (τ : Transcript X d T) (hτ : IsUnbiased (fun n => 3 * (2 + √(2 * n)))
      (Set.range (bestResponseEvent u)) τ)
    (hf : ∀ t, τ.forecast t ∈ C) (hs : ∀ t, τ.state t ∈ C) :
    responseSwapRegret u τ ≤ 2 * L * 3 * (√((m + 1) * 2 / T) + (m + 1) * 2 / T) :=
  responseSwapRegret_le_sqrt (U := {u}) hC (by simpa using hu) (by simp) (by norm_num)
    (by norm_num) hτ hf hs u rfl

end CSLibExtTest.MachineLearning.UnbiasedPrediction
