/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.Limit
public import PhyslibExt.Astrophysics.ChandrasekharMass.ElectronGas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Consequences for truncated stars, high central densities and the Fermi gas

A full index-three polytrope loses mass when truncated and shrinks as its central density grows.

## i. Overview

Cutting the star strictly before its first zero leaves a shell with positive mass and
a positive pressure at the cut. For a full equilibrium at fixed composition, by contrast,
the surface is at a fixed dimensionless radius: its physical radius scales as `ρc^(-1/3)`.
The last section obtains the pressure law from the spin degeneracy and charge neutrality.

## ii. Key results

- `FreeSurfaceModel.truncation`: positive pressure and strictly smaller mass at every interior cut.
- `freeSurface_radius_tendsto_zero`: radii of physical equilibria tend to zero as `ρc → ∞`.
- `electron_pressure_of_neutrality`: the spin-degenerate state count fixes the upper limit
  of the kinetic pressure integral and gives `P = Kρ^(4/3)`.

## iii. Table of contents

- A. Truncation and the high-density radius
- B. Charge neutrality and the Fermi pressure

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), Eqs. (3.36)–(3.37), (4.11)–(4.12),
  and (4.21)–(4.22).
- S. Chandrasekhar, [*The Maximum Mass of Ideal White Dwarfs*](https://doi.org/10.1086/143324)
  (1931), for the limiting equation of state and mass.

## A. Truncation and the high-density radius
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- Truncating a free-surface equilibrium strictly inside its surface removes a
positive shell of mass; the pressure at the cut is strictly positive. -/
lemma FreeSurfaceModel.truncation {K G R : ℝ} {ρ P : ℝ → ℝ} (h : FreeSurfaceModel K G R ρ P)
    {b : ℝ} (hb : b ∈ Ico 0 R) : 0 < P b ∧ mass ρ b < mass ρ R := by
  refine ⟨h.eos b hb ▸ mul_pos h.K_pos (Real.rpow_pos_of_pos (h.density_pos b hb) _), ?_⟩
  let f := fun r : ℝ => 4 * π * r ^ 2 * Function.update ρ R 0 r
  have hc : ContinuousOn f (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul h.close.ρ_cont
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb.1
    (hc.mono (Icc_subset_Icc le_rfl hb.2.le))
  have hj := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb.2.le
    (hc.mono (Icc_subset_Icc hb.1 le_rfl))
  have hp : 0 < ∫ r in b..R, f r := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hj _ hb.2
    intro r hr
    have hρ := h.close.ρ_pos r ⟨hb.1.trans hr.1.le, hr.2⟩
    have hr' := hb.1.trans_lt hr.1
    dsimp only [f]
    positivity
  rw [← mass_update_surface ρ R b, ← mass_update_surface ρ R R]
  change (∫ r in (0 : ℝ)..b, f r) < ∫ r in (0 : ℝ)..R, f r
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact lt_add_of_pos_right _ hp

/-- For every family of free-surface equilibria with fixed composition and physical
constants, radii tend to zero as central density tends to infinity. -/
theorem freeSurface_radius_tendsto_zero {H G m : ℝ} (hH : 0 < H) (hm : 0 < m)
    {R : ℝ → ℝ} {ρ P : ℝ → ℝ → ℝ}
    (hs : ∀ x, 0 < x → FreeSurfaceModel (electronPressureCoeff H m) G (R x) (ρ x) (P x))
    (hc : ∀ x, 0 < x → ρ x 0 = x) : Tendsto R atTop (𝓝 0) := by
  obtain ⟨z, _, _, _, _, hall⟩ := hydrostatic_chandrasekharMass
  apply (radius_tendsto_zero (electronPressureCoeff H m) G z).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h := hs x hx
  have he := (hall hH hm h.close).1
  rw [Function.update_of_ne h.R_pos.ne, hc x hx] at he
  exact he.symm

/-! ## B. Charge neutrality and the Fermi pressure -/

/-- Spin degeneracy two gives the number-density integral `pF³ / (3π²ℏ³)`.
Together with charge neutrality this fixes the Fermi momentum used in the pressure law. -/
lemma electron_number_density {ℏ : ℝ} (hℏ : 0 < ℏ) (pF : ℝ) :
    (8 * π / (2 * π * ℏ) ^ 3) * (∫ p in (0 : ℝ)..pF, p ^ 2) = pF ^ 3 / (3 * π ^ 2 * ℏ ^ 3) := by
  rw [integral_pow]
  norm_num
  field_simp
  ring

/-- Let `ℏ, c, m > 0`, `ρ ≥ 0` and `p_F ≥ 0`. If the number density
`8π/(2πℏ)³ ∫₀^{p_F} p² dp` of electrons with two spin states equals `ρ/m` (charge neutrality),
then the kinetic pressure `8πc/(3(2πℏ)³) ∫₀^{p_F} p³ dp` equals
`electronPressureCoeff (ℏc) m * ρ^(4/3)`. -/
theorem electron_pressure_of_neutrality {ℏ c m ρ pF : ℝ} (hh : 0 < ℏ) (hc : 0 < c)
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hp : 0 ≤ pF)
    (hN : (8 * π / (2 * π * ℏ) ^ 3) * (∫ p in (0 : ℝ)..pF, p ^ 2) = ρ / m) :
    (8 * π * c / (3 * (2 * π * ℏ) ^ 3)) * (∫ p in (0 : ℝ)..pF, p ^ 3) =
      electronPressureCoeff (ℏ * c) m * ρ ^ (4 / 3 : ℝ) := by
  rw [electron_number_density hh] at hN
  have hp3 : (pF / ℏ) ^ 3 = 3 * π ^ 2 * (ρ / m) := by
    rw [div_pow, ← hN]
    field_simp
  have hroot := congrArg (fun u : ℝ => u ^ (1 / 3 : ℝ)) hp3
  change ((pF / ℏ) ^ 3) ^ (1 / 3 : ℝ) = (3 * π ^ 2 * (ρ / m)) ^ (1 / 3 : ℝ) at hroot
  rw [← Real.rpow_natCast_mul (div_nonneg hp hh.le),
    show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hroot
  have he : pF = ℏ * (3 * π ^ 2 * (ρ / m)) ^ (1 / 3 : ℝ) := by
    rw [← hroot, mul_div_cancel₀ _ hh.ne']
  rw [he]
  exact ultraRelativisticPressure hh hc hm hρ

end PhyslibExt.Astrophysics.WhiteDwarf
