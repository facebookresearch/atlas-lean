/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MIRDDosimetry

/-! Tests for the MIRD absorbed dose: concrete S values, the conventions for a zero target mass
and a non-integrable activity, the time-integrated activity of a mono-exponential curve, the
effective half-life, and a two-source dose. -/

open Real Set MeasureTheory

namespace DomainsTest.Biology.Biophysics.MIRDDosimetry

open Domains.Biology.Biophysics.MIRDDosimetry
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)

-- The absorbed fraction `1 / 2`.
private noncomputable def halfFraction : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `Δ = 2`, `φ = 1 / 2`, `M = 4`: `S = 2 · (1 / 2) / 4 = 1 / 4`. -/
example : sValue (σ := Unit) 2 (fun _ _ ↦ halfFraction) (fun _ : Unit ↦ 4) () () = 1 / 4 := by
  norm_num [sValue, halfFraction]

/-- Convention: a zero target mass gives the S value `0`. -/
example (Δ : ℝ) (φ : Unit → Unit → unitInterval) : sValue Δ φ (fun _ ↦ 0) () () = 0 := by
  simp [sValue]

/-- Convention: a constant activity is not integrable on `(0, ∞)`, and its time-integrated
activity is `0`. -/
example : timeIntegratedActivity (fun _ ↦ 1) = 0 := by
  simp [timeIntegratedActivity, measureReal_def, Real.volume_Ioi]

/-- Uptake `f_S = 1 / 2` of `A₀ = 12`, `λ_B = 1`, `λ_P = 2`: `Ã = 6 / 3 = 2`, which is also
`f_S A₀ T_e / log 2` with `T_e = log 2 / 3`. -/
example : timeIntegratedActivity (fun t ↦ 1 / 2 * 12 * exp (-(1 + 2) * t)) = 2 ∧
    halfLife (1 + 2) = log 2 / 3 := by
  have h := ((absorbedDose_timeIntegratedActivity_monoExponential (σ := Unit) (τ := Unit)
    (fun _ t ↦ 1 / 2 * 12 * exp (-(1 + 2) * t)) 0 (fun _ _ ↦ 0) (fun _ ↦ 1)).2 () (1 / 2) 12 1 2
    one_pos two_pos fun _ _ ↦ rfl).2.2.1
  exact ⟨h.trans (by norm_num), by norm_num [halfLife]⟩

/-- Biological half-life `6` and physical half-life `3` give the effective half-life `2`, as
`1 / 2 = 1 / 6 + 1 / 3`. -/
example : halfLife (log 2 / 6 + log 2 / 3) = 2 := by
  have hlog : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [halfLife]
  field_simp
  ring

/-- Two source regions, one target region: the source `true` holds `6 e^{-3t}` (`Ã = 2`), the
source `false` holds nothing (`Ã = 0`); with `Δ = 3`, `φ = 1 / 2` and `M = 1` the dose is
`2 · 3 · (1 / 2) / 1 = 3`. -/
example : absorbedDose (σ := Bool)
    (fun s t ↦ if s then 1 / 2 * 12 * exp (-(1 + 2) * t) else 0) 3
    (fun (_ : Unit) _ ↦ halfFraction) (fun _ ↦ 1) () = 3 := by
  have h := absorbedDose_timeIntegratedActivity_monoExponential (σ := Bool)
    (fun s t ↦ if s then 1 / 2 * 12 * exp (-(1 + 2) * t) else 0) 3
    (fun (_ : Unit) _ ↦ halfFraction) (fun _ ↦ 1)
  rw [h.1 (), Fintype.sum_bool, (h.2 true (1 / 2) 12 1 2 one_pos two_pos fun _ _ ↦ rfl).2.2.1]
  simp [timeIntegratedActivity, halfFraction]
  norm_num

end DomainsTest.Biology.Biophysics.MIRDDosimetry
