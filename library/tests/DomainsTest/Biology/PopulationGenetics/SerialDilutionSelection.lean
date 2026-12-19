/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SerialDilutionSelection
import Mathlib.Tactic

/-!
# Tests for selection on growth traits under serial dilution

A two-strain culture, a wild type with lag time `0` and a mutant with lag time `1`, both with
growth rate `1` and yield `1`, started in equal proportions with `R = 1` and diluted by
`D = (e² + e) / 2`: time `2` is a saturation time for the bottleneck `N₀ = R Ȳ / D`, so the
hypotheses of `IsSaturationTime.unique`, `sum_cellCount_div_eq_mul_effectiveYield_div` and
`selectionCoeff_two_strains` can be met.
-/

@[expose] public noncomputable section

open Real Domains.Biology.PopulationGenetics.SerialDilutionSelection

namespace DomainsTest.Biology.PopulationGenetics.SerialDilutionSelection

/-- The traits of a wild type with lag time `0` and of a mutant with lag time `1`, both with
growth rate `1` and yield `1`. -/
def lagMutant : Fin 2 → GrowthTraits := ![⟨0, 1, 1⟩, ⟨1, 1, 1⟩]

/-- The initial frequencies `1/2` and `1/2`. -/
def half : Fin 2 → ℝ := fun _ => 1 / 2

/-- The dilution factor `(e² + e) / 2`. -/
def dil : ℝ := (exp 2 + exp 1) / 2

theorem dil_pos : 0 < dil := by unfold dil; positivity

theorem one_le_dil : 1 ≤ dil := by
  have h2 : 1 ≤ exp 2 := one_le_exp (by norm_num)
  have h1 : 1 ≤ exp 1 := one_le_exp (by norm_num)
  unfold dil
  linarith

theorem effectiveYield_lagMutant_half : effectiveYield lagMutant half = 1 := by
  simp [effectiveYield, lagMutant, half, Fin.sum_univ_two]
  norm_num

/-- Time `2` is a saturation time of the culture for `R = 1` and the bottleneck
`N₀ = R Ȳ / D` with `D = (e² + e) / 2`. -/
theorem isSaturationTime_lagMutant_half :
    IsSaturationTime 1 (1 * effectiveYield lagMutant half / dil) lagMutant half 2 := by
  refine ⟨fun k => by fin_cases k <;> norm_num [lagMutant], ?_⟩
  rw [effectiveYield_lagMutant_half]
  have hd : dil ≠ 0 := dil_pos.ne'
  simp only [Fin.sum_univ_two, cellCount, lagMutant, half]
  norm_num
  field_simp
  unfold dil
  ring

/-- `IsSaturationTime.unique` applies to the culture: every saturation time for `R = 1` and the
bottleneck `N₀ = R Ȳ / D` with `D = (e² + e) / 2` equals `2`. -/
example (t : ℝ)
    (ht : IsSaturationTime 1 (1 * effectiveYield lagMutant half / dil) lagMutant half t) :
    t = 2 :=
  ht.unique (by rw [effectiveYield_lagMutant_half, one_mul]; exact div_pos one_pos dil_pos)
    (fun k => by fin_cases k <;> norm_num [lagMutant])
    (fun k => by fin_cases k <;> norm_num [lagMutant])
    (fun _ => by norm_num [half]) ⟨0, by norm_num [half]⟩ isSaturationTime_lagMutant_half

/-- `sum_cellCount_div_eq_mul_effectiveYield_div` applies to the culture, whose total count at the
saturation time `2` is nonzero. -/
example :
    (∑ k, cellCount (lagMutant k) (1 * effectiveYield lagMutant half / dil * half k) 2) / dil =
      1 * effectiveYield lagMutant
        (fun k => cellCount (lagMutant k) (1 * effectiveYield lagMutant half / dil * half k) 2 /
          ∑ l, cellCount (lagMutant l) (1 * effectiveYield lagMutant half / dil * half l) 2) /
        dil := by
  refine sum_cellCount_div_eq_mul_effectiveYield_div one_ne_zero
    (fun k => by fin_cases k <;> norm_num [lagMutant]) isSaturationTime_lagMutant_half ?_
  rw [effectiveYield_lagMutant_half]
  have : 0 < dil := dil_pos
  simp only [Fin.sum_univ_two, cellCount, half]
  positivity

/-- The case `γ = 0` of `selectionCoeff_two_strains` applies to the culture: the selection
coefficient of the mutant against the wild type over the cycle saturating at time `2` is `-1`. -/
example :
    selectionCoeff (fun k => 1 * effectiveYield lagMutant half / dil * half k)
      (fun k => cellCount (lagMutant k) (1 * effectiveYield lagMutant half / dil * half k) 2)
      1 0 = -1 := by
  have h := selectionCoeff_two_strains (g := lagMutant) (x := half) one_pos dil_pos
    (fun k => by fin_cases k <;> norm_num [lagMutant]) (by norm_num [lagMutant])
    (fun _ => by norm_num [half]) isSaturationTime_lagMutant_half rfl rfl rfl rfl
  have hγ : ((lagMutant 1).rate - (lagMutant 0).rate) / (lagMutant 0).rate = 0 := by
    norm_num [lagMutant]
  rw [h.2.2.2.2 hγ]
  norm_num [lagMutant]

/-- The bound of item 3 of `selectionCoeff_two_strains` applies to the culture, where
`D = (e² + e) / 2 ≥ 1` and `γ = 0`. -/
example :
    |selectionCoeff (fun k => 1 * effectiveYield lagMutant half / dil * half k)
        (fun k => cellCount (lagMutant k) (1 * effectiveYield lagMutant half / dil * half k) 2)
        1 0 -
      (((lagMutant 1).rate - (lagMutant 0).rate) / (lagMutant 0).rate * log dil -
        ((lagMutant 1).lag - (lagMutant 0).lag) * (lagMutant 0).rate)| ≤
      |((lagMutant 1).rate - (lagMutant 0).rate) / (lagMutant 0).rate| *
        (4 * |((lagMutant 1).lag - (lagMutant 0).lag) * (lagMutant 0).rate| +
          2 * |((lagMutant 1).rate - (lagMutant 0).rate) / (lagMutant 0).rate| * log dil) := by
  have h := selectionCoeff_two_strains (g := lagMutant) (x := half) one_pos dil_pos
    (fun k => by fin_cases k <;> norm_num [lagMutant]) (by norm_num [lagMutant])
    (fun _ => by norm_num [half]) isSaturationTime_lagMutant_half rfl rfl rfl rfl
  exact h.2.2.2.1 one_le_dil (by norm_num [lagMutant])

end DomainsTest.Biology.PopulationGenetics.SerialDilutionSelection
