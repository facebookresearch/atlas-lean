/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.BackgroundCorrectedFluorescence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the background-corrected integrated fluorescence estimate
-/

open Finset MeasureTheory Domains.Biology.Biophysics.BackgroundCorrectedFluorescence

namespace DomainsTest.Biology.Biophysics.BackgroundCorrectedFluorescence

/-- Pixels `0, 1` of a four-pixel image as the object region, pixels `2, 3` as the background. -/
def regions : {p : Finset (Fin 4) × Finset (Fin 4) // Disjoint p.1 p.2 ∧ p.1.Nonempty ∧
    p.2.Nonempty} :=
  ⟨({0, 1}, {2, 3}), by decide, ⟨0, by decide⟩, ⟨2, by decide⟩⟩

lemma card_object : #regions.1.1 = 2 := rfl

lemma card_background : #regions.1.2 = 2 := rfl

-- Readings `5, 7` on the object and `1, 3` on the background: `12 - (2 / 2) * 4 = 8`.
lemma estimate_eight : integratedEstimate regions ![5, 7, 1, 3] = 8 := by
  rw [integratedEstimate_eq, card_object, card_background]
  simp [regions]
  norm_num

-- Adding `10` to every reading leaves the estimate at `8`.
example : integratedEstimate regions (fun k => (![5, 7, 1, 3] : Fin 4 → ℝ) k + 10) = 8 := by
  rw [integratedEstimate_add_const, estimate_eight]

-- A background brighter than the object gives a negative estimate, which is not clipped.
example : integratedEstimate regions ![0, 0, 1, 1] = -2 := by
  rw [integratedEstimate_eq, card_object, card_background]
  simp [regions]
  norm_num

example : ∃ I : Fin 4 → ℝ, integratedEstimate regions I < 0 :=
  exists_integratedEstimate_neg regions

-- Readings `5, 5, 3, 3` under a point mass, read as signal `4, 4, 0, 0` plus background
-- `1, 1, 3, 3`: the integral of the estimate minus the object signal `8` is `2 * (1 - 3) = -4`.
example : ∫ _ : Unit, integratedEstimate regions (fun k => (![5, 5, 3, 3] : Fin 4 → ℝ) k)
    ∂Measure.dirac () = 4 := by
  have h := integral_integratedEstimate_sub_sum regions (Measure.dirac ())
    (fun k _ => (![5, 5, 3, 3] : Fin 4 → ℝ) k) (fun _ => integrable_const _) ![4, 4, 0, 0]
    ![1, 1, 3, 3] (fun k => by fin_cases k <;> simp <;> norm_num)
  have hbR : ∑ i ∈ regions.1.1, (![1, 1, 3, 3] : Fin 4 → ℝ) i = 2 := by
    simp [regions]
    norm_num
  have hbB : ∑ j ∈ regions.1.2, (![1, 1, 3, 3] : Fin 4 → ℝ) j = 6 := by
    simp [regions]
    norm_num
  have hsR : ∑ i ∈ regions.1.1, (![4, 4, 0, 0] : Fin 4 → ℝ) i = 8 := by
    simp [regions]
    norm_num
  have hsB : ∑ j ∈ regions.1.2, (![4, 4, 0, 0] : Fin 4 → ℝ) j = 0 := by
    simp [regions]
  rw [hbR, hbB, hsR, hsB, card_object, card_background] at h
  push_cast at h
  linarith

-- Signal `4, 4` on the object only and a uniform background `2`: the integral of the estimate is
-- the object signal `8`.
example : ∫ _ : Unit, integratedEstimate regions (fun k => (![6, 6, 2, 2] : Fin 4 → ℝ) k)
    ∂Measure.dirac () = 8 := by
  have h := integral_integratedEstimate_sub_sum regions (Measure.dirac ())
    (fun k _ => (![6, 6, 2, 2] : Fin 4 → ℝ) k) (fun _ => integrable_const _) ![4, 4, 0, 0]
    (fun _ => 2) (fun k => by fin_cases k <;> simp <;> norm_num)
  have hb : ∀ t : Finset (Fin 4), ∑ i ∈ t, (fun _ => (2 : ℝ)) i = 2 * #t := fun t => by
    simp [mul_comm]
  have hsR : ∑ i ∈ regions.1.1, (![4, 4, 0, 0] : Fin 4 → ℝ) i = 8 := by
    simp [regions]
    norm_num
  have hsB : ∑ j ∈ regions.1.2, (![4, 4, 0, 0] : Fin 4 → ℝ) j = 0 := by
    simp [regions]
  rw [hb, hb, hsR, hsB, card_object, card_background] at h
  push_cast at h
  linarith

end DomainsTest.Biology.Biophysics.BackgroundCorrectedFluorescence
