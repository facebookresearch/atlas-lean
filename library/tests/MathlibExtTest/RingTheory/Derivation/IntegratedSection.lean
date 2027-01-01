/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.ZMod.Defs
import MathlibExt.RingTheory.Derivation.IntegratedSection
import MathlibExt.RingTheory.MvPowerSeries.CausalEquation

open MvPowerSeries

-- Integration with zero constant term on formal power series in one variable.
example : ∃ P : MvPowerSeries Unit ℚ →ₗ[ℚ] MvPowerSeries Unit ℚ,
    (∀ f, pderiv () (P f) = f) ∧ (∀ f g, P f * P g = P (f * P g + P f * g)) ∧
    1 ∉ P.range := by
  let P : MvPowerSeries Unit ℚ →ₗ[ℚ] MvPowerSeries Unit ℚ :=
    { toFun := fun f => pIntegral () f 0
      map_add' := by
        intro f g
        ext n
        by_cases h : n () = 0 <;> simp [h, add_div]
      map_smul' := by
        intro r f
        ext n
        by_cases h : n () = 0 <;> simp [h, mul_div_assoc] }
  have hs (f) : pderiv () (P f) = f := pderiv_pIntegral () f 0
  have hc (f) : constantCoeff (P f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [P]
  obtain ⟨h, hunit⟩ := IntegratedSection.criterion (pderiv ()) P hs
  refine ⟨P, hs, h.mpr ?_, fun h1 => one_ne_zero (hunit h1)⟩
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  refine ⟨pderiv () (P f * P g), pderiv.ext ?_ ?_⟩
  · rintro ⟨⟩
    exact hs _
  · rw [hc, map_mul, hc, zero_mul]

-- In the zero algebra the image can contain the identity.
example : (1 : ZMod 1) = 0 := by
  let P : ZMod 1 →ₗ[ZMod 1] ZMod 1 := 0
  exact (IntegratedSection.criterion 0 P (fun _ => Subsingleton.elim _ _)).2
    ⟨0, Subsingleton.elim _ _⟩
