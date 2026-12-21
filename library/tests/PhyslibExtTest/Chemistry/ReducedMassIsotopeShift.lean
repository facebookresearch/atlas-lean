/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.ReducedMassIsotopeShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the reduced-mass isotope shift of hydrogenic lines

The ratio law, the blue-shift bound and the converse mass determination are checked on
the concrete masses `m_e = 1`, `M_H = 2`, `M_D = 3`, where the wavelength ratio is `8/9`
and the bound on the fractional shift is `1/3`; the converse is checked at the shift
`δ' = 1/4`, which determines `M = 8`.
-/

namespace PhyslibExtTest.Chemistry.ReducedMassIsotopeShift

open PhyslibExt.Physics
open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

example (H D : QuantumMechanics.HydrogenAtom 3)
    (hH_mass : H.m = 1 * 2 / (1 + 2))
    (hD_mass : D.m = 1 * 3 / (1 + 3))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (c : SpeedOfLight) (n₁ n₂ : ℕ) (htransition : n₁ < n₂) (lam_H lam_D : ℝ)
    (hH_wavelength : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat)
    (hD_wavelength : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat) :
    lam_D / lam_H = 8 / 9 := by
  have h1 : lam_D / lam_H = (1 * 2 / (1 + 2)) / (1 * 3 / (1 + 3)) :=
    (reduced_mass_isotope_shift 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      H D hH_mass hD_mass hk hcoupling c n₁ n₂ htransition lam_H lam_D
      hH_wavelength hD_wavelength).1.1
  have h2 : (1 * 2 / (1 + 2)) / (1 * 3 / (1 + 3)) = (8 / 9 : ℝ) := by norm_num
  rw [h2] at h1
  exact h1

example (H D : QuantumMechanics.HydrogenAtom 3)
    (hH_mass : H.m = 1 * 2 / (1 + 2))
    (hD_mass : D.m = 1 * 3 / (1 + 3))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (c : SpeedOfLight) (n₁ n₂ : ℕ) (htransition : n₁ < n₂) (lam_H lam_D : ℝ)
    (hH_wavelength : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat)
    (hD_wavelength : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat) :
    lam_D < lam_H ∧ 0 < (lam_H - lam_D) / lam_H ∧ (lam_H - lam_D) / lam_H < 1 / 3 := by
  obtain ⟨hlt, hpos, hbdd⟩ :=
    (reduced_mass_isotope_shift 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      H D hH_mass hD_mass hk hcoupling c n₁ n₂ htransition lam_H lam_D
      hH_wavelength hD_wavelength).2.1 (by norm_num)
  refine ⟨hlt, hpos, ?_⟩
  have hbd : ((1 : ℝ) / 2) / (1 + 1 / 2) = 1 / 3 := by norm_num
  have hbdd' : (lam_H - lam_D) / lam_H < ((1 : ℝ) / 2) / (1 + 1 / 2) := hbdd
  rw [hbd] at hbdd'
  exact hbdd'

example (H D : QuantumMechanics.HydrogenAtom 3)
    (hH_mass : H.m = 1 * 2 / (1 + 2))
    (hD_mass : D.m = 1 * 3 / (1 + 3))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (c : SpeedOfLight) (n₁ n₂ : ℕ) (htransition : n₁ < n₂) (lam_H lam_D : ℝ)
    (hH_wavelength : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat)
    (hD_wavelength : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat) :
    ∃ M : ℝ, 0 < M ∧ M = 8 ∧ M / 2 = 4 ∧ 1 < M / 2 ∧
      (∀ M' : ℝ, 0 < M' → (1 + 1 / M') / (1 + (1 : ℝ) / 2) = 1 - 1 / 4 → M' = 8) := by
  obtain ⟨M, hMpos, _heq, huniq, hratio, hgt1⟩ :=
    (reduced_mass_isotope_shift 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      H D hH_mass hD_mass hk hcoupling c n₁ n₂ htransition lam_H lam_D
      hH_wavelength hD_wavelength).2.2 (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hratio' : M / 2 = ((1 : ℝ) / 2) / ((1 / 2) - (1 / 4) * (1 + 1 / 2)) := hratio
  have hval : ((1 : ℝ) / 2) / ((1 / 2) - (1 / 4) * (1 + 1 / 2)) = 4 := by norm_num
  rw [hval] at hratio'
  have hM8 : M = 8 := by linarith
  have hgt1' : (1 : ℝ) < M / 2 := hgt1
  have huniq8 : ∀ M' : ℝ, 0 < M' → (1 + 1 / M') / (1 + (1 : ℝ) / 2) = 1 - 1 / 4 →
      M' = 8 := by
    intro M' h0 heq'
    exact (huniq M' h0 heq').trans hM8
  exact ⟨M, hMpos, hM8, hratio', hgt1', huniq8⟩

end PhyslibExtTest.Chemistry.ReducedMassIsotopeShift
