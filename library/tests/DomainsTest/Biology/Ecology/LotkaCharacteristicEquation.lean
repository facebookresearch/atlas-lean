/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LotkaCharacteristicEquation

/-! Tests for the dominance of the real root of the Lotka characteristic equation. The uniform
net maternity function `φ = 1` on `[0, 1]` has net reproduction number `R₀ = 1`, so its real
root is `r = 0`, and every other complex root of `∫ e^{-za} φ(a) da = 1` has negative real part.
For any net maternity function, every complex root has real part at most the real root. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.LotkaCharacteristicEquation

open MeasureTheory Real
open Domains.Biology.Ecology.LotkaCharacteristicRoot (IsNetMaternity charFun charFun_zero)
open WantedExt.Biology.Ecology.LotkaCharacteristicEquationWanted

/-- The uniform net maternity function on the age span `[0, 1]`. -/
noncomputable def uniformMaternity : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1

theorem integral_uniformMaternity : ∫ a, uniformMaternity a = 1 := by
  simp [uniformMaternity, integral_indicator_one measurableSet_Icc]

theorem isNetMaternity_uniformMaternity : IsNetMaternity uniformMaternity where
  measurable := measurable_const.indicator measurableSet_Icc
  nonneg a := Set.indicator_nonneg (fun _ _ => zero_le_one) a
  eq_zero_of_neg a ha :=
    Set.indicator_of_notMem (fun h : a ∈ Set.Icc (0 : ℝ) 1 => (not_le.2 ha) h.1) _
  exists_eq_zero_of_gt :=
    ⟨1, fun a ha => Set.indicator_of_notMem (fun h : a ∈ Set.Icc (0 : ℝ) 1 => (not_le.2 ha) h.2) _⟩
  not_ae_eq_zero h := by
    have h1 := integral_uniformMaternity
    rw [integral_congr_ae h] at h1
    simp at h1
  integrable_exp s := by
    have hfun : (fun a => exp (-(s * a)) * uniformMaternity a) =
        (Set.Icc (0 : ℝ) 1).indicator fun a => exp (-(s * a)) := by
      funext a
      by_cases ha : a ∈ Set.Icc (0 : ℝ) 1 <;> simp [uniformMaternity, ha]
    rw [hfun]
    exact ((continuous_const.mul continuous_id).neg.rexp.integrableOn_Icc).integrable_indicator
      measurableSet_Icc

/-- The real root of the uniform maternity function is `0`, since `R₀ = 1`. -/
theorem charFun_uniformMaternity_zero : charFun uniformMaternity 0 = 1 := by
  rw [charFun_zero, integral_uniformMaternity]

/-- Every complex root `z ≠ 0` for the uniform maternity function on `[0, 1]` lies in
the open left half-plane. -/
example {z : ℂ} (hz : charFunComplex uniformMaternity z = 1) (hz0 : z ≠ 0) : z.re < 0 := by
  have := re_lt_of_charFunComplex_eq_one isNetMaternity_uniformMaternity
    charFun_uniformMaternity_zero hz (by simpa using hz0)
  simpa using this

/-- Corollary: every complex root has real part at most the real root. -/
example {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) {r : ℝ} (hr : charFun φ r = 1) {z : ℂ}
    (hz : charFunComplex φ z = 1) : z.re ≤ r := by
  by_cases hzr : z = r
  · simp [hzr]
  · exact (re_lt_of_charFunComplex_eq_one hφ hr hz hzr).le

end DomainsTest.Biology.Ecology.LotkaCharacteristicEquation
