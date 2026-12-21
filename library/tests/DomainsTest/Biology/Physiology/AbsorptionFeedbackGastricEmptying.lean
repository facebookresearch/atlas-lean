/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.AbsorptionFeedbackGastricEmptying
import Mathlib.Tactic.NormNum

/-!
# Tests for absorption-feedback control of gastric emptying

A stomach with `StomN0 = 2`, `γ0 = 1` and threshold `Amax = 1`, fed by constant absorption rates
`A = 0`, `A = 1` and `A = 2`. Each rate comes from a constant intestinal profile on `[0, 1]` with
`Ka = 1`, so all hypotheses of `stomach_nutrient_mass` hold, and the trajectory starts at `2`.
Below and at the threshold the stomach empties at rate `1`, so the mass at time `1` is
`2 * exp (-1)`; above it emptying stops and the mass stays `2`. These pin the orientation of
the switch and its convention at equality.

Source: T. E. Moxon, P. Nimmegeers, D. Telen, P. J. Fryer, J. Van Impe and S. Bakalis, "Effect of
chyme viscosity and nutrient feedback mechanism on gastric emptying", Chemical Engineering Science
171 (2017), 318–330, section 2, Eqs. (6)–(7), https://doi.org/10.1016/j.ces.2017.05.048.
-/

namespace DomainsTest.Biology.AbsorptionFeedbackGastricEmptying

open MeasureTheory WantedExt.Biology.AbsorptionFeedbackGastricEmptyingWanted

/-- The trajectory for a constant absorption rate `c`, produced by the constant intestinal
profile `c` on `[0, 1]` with `Ka = 1`. -/
private noncomputable def trajectory (c : ℝ) (hc : 0 ≤ c) :
    {StomN : ℝ → ℝ //
      StomN 0 = 2 ∧
      (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval StomN 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        HasDerivAt StomN (-(if (1 : ℝ) < c then 0 else 1) * StomN t) t} :=
  stomach_nutrient_mass 1 2 1 1 1 (fun _ ↦ c) (fun _ _ ↦ c) one_pos (by norm_num) zero_le_one
    one_pos one_pos measurable_const (fun _ _ ↦ hc)
    (fun _ _ ↦ integrableOn_const measure_Icc_lt_top.ne) (fun _ _ _ _ ↦ hc) (fun _ _ ↦ by simp)

/-- The integral of a constant switched rate over `[0, 1]`. -/
private theorem integral_switch (r : ℝ) :
    ∫ s in (0 : ℝ)..1, (Set.Ici (0 : ℝ)).indicator (fun _ ↦ r) s = r := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ r) fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact Set.indicator_of_mem (Set.mem_Ici.mpr hs.1) _]
  simp

/-- Every trajectory starts at the initial mass `2`. -/
example (c : ℝ) (hc : 0 ≤ c) : (trajectory c hc).1 0 = 2 :=
  (trajectory c hc).2.1

/-- Below the threshold (`A = 0 < 1`) the stomach empties at rate `γ0 = 1`. -/
example : (trajectory 0 le_rfl).1 1 = 2 * Real.exp (-1) := by
  simp only [trajectory, stomach_nutrient_mass]
  rw [integral_switch]
  norm_num

/-- At the threshold (`A = 1`) the stomach still empties: equality takes the `γ0` branch. -/
example : (trajectory 1 zero_le_one).1 1 = 2 * Real.exp (-1) := by
  simp only [trajectory, stomach_nutrient_mass]
  rw [integral_switch]
  norm_num

/-- Above the threshold (`A = 2 > 1`) emptying stops and the mass stays `2`. -/
example : (trajectory 2 zero_le_two).1 1 = 2 := by
  simp only [trajectory, stomach_nutrient_mass]
  rw [integral_switch]
  norm_num

end DomainsTest.Biology.AbsorptionFeedbackGastricEmptying
