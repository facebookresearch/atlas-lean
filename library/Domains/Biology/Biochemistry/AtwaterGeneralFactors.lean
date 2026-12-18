/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Atwater general factors for food energy

This is the three-component kilocalorie calculation, not a measurement of food energy.
The masses are in grams. Carbohydrate is determined by difference and includes fibre;
there is no separate fibre or alcohol term. The real-valued formula extends to signed
inputs for algebraic identities, but the bounds concern nonnegative food masses.

## References

* Food and Agriculture Organization of the United Nations, *Food energy – methods of
  analysis and conversion factors*, FAO Food and Nutrition Paper 77 (2003), §3.5.1,
  https://www.fao.org/4/y5022e/y5022e04.htm. The arithmetic consequences are derived here.
-/

namespace Domains.Biology.Biochemistry.AtwaterGeneralFactors

/-- The Atwater energy estimate in kilocalories is `4 * carb + 9 * fat + 4 * protein`,
where the inputs are in grams and carbohydrate is determined by difference, including fibre.
This calculation has no separate fibre or alcohol term. Source: FAO Food and Nutrition
Paper 77 (2003), §3.5.1, https://www.fao.org/4/y5022e/y5022e04.htm. -/
@[expose] public noncomputable def energyKcal (carb fat protein : ℝ) : ℝ :=
  4 * carb + 9 * fat + 4 * protein

/-- The energy estimate of the componentwise sum of two portions is the sum of the estimates,
by the fixed FAO §3.5.1 factors. -/
public theorem energyKcal_add (c₁ f₁ p₁ c₂ f₂ p₂ : ℝ) :
    energyKcal (c₁ + c₂) (f₁ + f₂) (p₁ + p₂) = energyKcal c₁ f₁ p₁ + energyKcal c₂ f₂ p₂ := by
  unfold energyKcal
  ring

/-- Scaling all three inputs by `k` scales the estimate by `k`, by the fixed FAO §3.5.1
factors. -/
public theorem energyKcal_scale (k carb fat protein : ℝ) :
    energyKcal (k * carb) (k * fat) (k * protein) = k * energyKcal carb fat protein := by
  unfold energyKcal
  ring

/-- With nonnegative masses, the Atwater estimate is zero exactly when the total mass of the
three components is zero. This follows from the positive FAO §3.5.1 factors. -/
public theorem energyKcal_eq_zero_iff {carb fat protein : ℝ}
    (hc : 0 ≤ carb) (hf : 0 ≤ fat) (hp : 0 ≤ protein) :
    energyKcal carb fat protein = 0 ↔ carb + fat + protein = 0 := by
  unfold energyKcal
  constructor <;> intro h <;> linarith

private theorem energyKcal_eq_mass_and_fat (carb fat protein : ℝ) :
    energyKcal carb fat protein = 4 * (carb + fat + protein) + 5 * fat := by
  unfold energyKcal
  ring

/-- When the sum `carb + fat + protein` of the three component masses is positive, the
Atwater estimate divided by that sum is `4 + 5 * (fat / (carb + fat + protein))`, in
kilocalories per gram of the three components, not per gram of the whole food.
The formula is derived here from the FAO §3.5.1 factors. -/
public theorem energyKcal_per_gram {carb fat protein : ℝ} (hm : 0 < carb + fat + protein) :
    energyKcal carb fat protein / (carb + fat + protein) =
      4 + 5 * (fat / (carb + fat + protein)) := by
  rw [energyKcal_eq_mass_and_fat]
  field_simp [hm.ne']

/-- For nonnegative component masses with positive sum `carb + fat + protein`, the Atwater
energy divided by that sum lies between 4 and 9 kilocalories per gram of those components,
not per gram of the whole food. Equality at 4 holds exactly when `fat = 0`; equality at 9
holds exactly when `carb = 0` and `protein = 0`. These bounds are derived here from the
FAO §3.5.1 factors. -/
public theorem energyKcal_per_gram_bounds {carb fat protein : ℝ}
    (hc : 0 ≤ carb) (hf : 0 ≤ fat) (hp : 0 ≤ protein) (hm : 0 < carb + fat + protein) :
    let density := energyKcal carb fat protein / (carb + fat + protein)
    4 ≤ density ∧ density ≤ 9 ∧ (density = 4 ↔ fat = 0) ∧
      (density = 9 ↔ carb = 0 ∧ protein = 0) := by
  dsimp only
  refine ⟨(le_div_iff₀ hm).2 ?_, (div_le_iff₀ hm).2 ?_, ?_, ?_⟩
  · unfold energyKcal
    linarith
  · unfold energyKcal
    linarith
  · rw [div_eq_iff hm.ne']
    unfold energyKcal
    constructor <;> intro h <;> linarith
  · rw [div_eq_iff hm.ne']
    unfold energyKcal
    constructor
    · intro h
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hc₀, hp₀⟩
      linarith

/-- For positive Atwater energy, the shares `4 * carb / energy`, `9 * fat / energy` and
`4 * protein / energy` sum to one. The fat share also equals `9 * fat / (4 * M + 5 * fat)`,
where `M = carb + fat + protein` is the sum of the three component masses, not the mass
of the whole food. Both identities are derived here from the FAO §3.5.1 factors. -/
public theorem energyKcal_shares {carb fat protein : ℝ} (he : 0 < energyKcal carb fat protein) :
    let energy := energyKcal carb fat protein
    (4 * carb / energy + 9 * fat / energy + 4 * protein / energy = 1) ∧
      9 * fat / energy = 9 * fat / (4 * (carb + fat + protein) + 5 * fat) := by
  dsimp only
  constructor
  · rw [← add_div, ← add_div]
    exact div_self he.ne'
  · rw [energyKcal_eq_mass_and_fat]

/-- Transferring `x` grams from carbohydrate to fat, with `0 ≤ x ≤ carb`, increases the
estimate by `5 * x` kilocalories. This is the difference of the FAO §3.5.1 factors. -/
public theorem energyKcal_replace_carb_with_fat {carb fat protein x : ℝ}
    (_hx : 0 ≤ x ∧ x ≤ carb) :
    energyKcal (carb - x) (fat + x) protein - energyKcal carb fat protein = 5 * x := by
  unfold energyKcal
  ring

/-- Transferring `x` grams from protein to fat, with `0 ≤ x ≤ protein`, increases the
estimate by `5 * x` kilocalories. This is the difference of the FAO §3.5.1 factors. -/
public theorem energyKcal_replace_protein_with_fat {carb fat protein x : ℝ}
    (_hx : 0 ≤ x ∧ x ≤ protein) :
    energyKcal carb (fat + x) (protein - x) - energyKcal carb fat protein = 5 * x := by
  unfold energyKcal
  ring

/-- The estimate for a gram of fat is `2.25` times that for a gram of carbohydrate or of
protein, by the ratio `9 / 4` of the FAO §3.5.1 factors. -/
public theorem energyKcal_fat_factor_ratios :
    energyKcal 0 1 0 / energyKcal 1 0 0 = (9 : ℝ) / 4 ∧
      energyKcal 0 1 0 / energyKcal 0 0 1 = (9 : ℝ) / 4 ∧ (9 : ℝ) / 4 = 2.25 := by
  norm_num [energyKcal]

end Domains.Biology.Biochemistry.AtwaterGeneralFactors
