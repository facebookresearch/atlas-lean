/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.BiomedicalImaging.PhotopeakEnergyResolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Photopeak energy resolution checks

A triangular peak of height one at `E₀ = 662` on a zero background, with half-height points
`627` and `697`, so the full width at half maximum is `70`. The report gives fractional
resolution `70 / 662` and percentage resolution `100 * (70 / 662)`.
-/

public section

open WantedExt.Physics

namespace PhyslibExtTest.BiomedicalImaging.PhotopeakEnergyResolution

/-- A triangular peak of height one centred at `662` with half-width `70` at its base. -/
noncomputable def peak (E : ℝ) : ℝ := max 0 (1 - |E - 662| / 70)

theorem peak_center : peak 662 = 1 := by norm_num [peak]

theorem peak_left : peak 627 = 1 / 2 := by norm_num [peak, abs_of_neg]

theorem peak_right : peak 697 = 1 / 2 := by norm_num [peak, abs_of_pos]

theorem peak_le_one (E : ℝ) : peak E ≤ 1 := by
  unfold peak
  have h : 0 ≤ |E - 662| / 70 := by positivity
  exact max_le (by norm_num) (by linarith)

theorem halfmax_set :
    {E ∈ (Set.univ : Set ℝ) | (peak 662 - 0) / 2 ≤ peak E - 0} = Set.Icc 627 697 := by
  ext E
  simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, sub_zero, peak_center, Set.mem_Icc]
  unfold peak
  constructor
  · intro h
    have h' : 1 / 2 ≤ 1 - |E - 662| / 70 := by
      rcases le_max_iff.mp h with h | h
      · norm_num at h
      · exact h
    have habs : |E - 662| ≤ 35 := by linarith
    constructor <;> linarith [abs_le.mp habs]
  · rintro ⟨h1, h2⟩
    have habs : |E - 662| ≤ 35 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_max_of_le_right (by linarith)

/-- The report for this peak: energy `662`, fractional resolution `70 / 662` and percentage
resolution `100 * (70 / 662)`. -/
example :
    (photopeak_energy_resolution peak (fun _ => 0) Set.univ (E₀ := 662) (Elo := 627) (Ehi := 697)
      (by norm_num) (by norm_num) (by norm_num [peak_center])
      (fun E _ => by simpa [peak_center] using peak_le_one E) halfmax_set
      (by norm_num [peak_left, peak_center]) (by norm_num [peak_right, peak_center])).1 =
      (662, 70 / 662, 100 * (70 / 662)) := by
  obtain ⟨⟨a, b, c⟩, h1, h2, h3, -⟩ := (photopeak_energy_resolution peak (fun _ => 0) Set.univ
    (E₀ := 662) (Elo := 627) (Ehi := 697) (by norm_num) (by norm_num) (by norm_num [peak_center])
    (fun E _ => by simpa [peak_center] using peak_le_one E) halfmax_set
    (by norm_num [peak_left, peak_center]) (by norm_num [peak_right, peak_center]))
  simp only at h1 h2 h3 ⊢
  subst h1
  rw [h3, h2]
  norm_num

end PhyslibExtTest.BiomedicalImaging.PhotopeakEnergyResolution
