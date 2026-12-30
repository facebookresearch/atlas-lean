/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Tests for the finite classical Coulomb jellium energy -/

namespace MathlibExtTest.Geometry.FiniteClassicalCoulombJelliumEnergy

open MeasureTheory MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergyWanted

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

-- The general energy is the three-term formula, for any number of points, region and points.
example (N : ℕ) (Ω : Set ℝ³) (x : Fin N → ℝ³) :
    jelliumEnergyFormula N Ω x =
      ((∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
        - (∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹))
        + (1 / 2) * (∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)) :=
  rfl

-- Outside the hypotheses of the jellium model: two coincident points and an empty background,
-- whose volume is not the number of points, give energy `0`.
example (p : ℝ³) : jelliumEnergyFormula 2 ∅ (fun _ => p) = 0 := by
  simp [jelliumEnergyFormula]

-- The energy of the jellium model is the general energy.
example (N : ℕ) (hN : 0 < N) (Ω : Set ℝ³) (hΩmeas : MeasurableSet Ω)
    (hΩbdd : Bornology.IsBounded Ω) (hΩvol : (volume Ω).toReal = N) (x : Fin N → ℝ³)
    (hx : Function.Injective x) :
    (jelliumEnergy N hN Ω hΩmeas hΩbdd hΩvol x hx).1 = jelliumEnergyFormula N Ω x :=
  rfl

-- The energy has the defining formula.
example (N : ℕ) (hN : 0 < N) (Ω : Set ℝ³) (hΩmeas : MeasurableSet Ω)
    (hΩbdd : Bornology.IsBounded Ω) (hΩvol : (volume Ω).toReal = N) (x : Fin N → ℝ³)
    (hx : Function.Injective x) :
    (jelliumEnergy N hN Ω hΩmeas hΩbdd hΩvol x hx).1 =
      ((∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
        - (∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹))
        + (1 / 2) * (∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)) :=
  (jelliumEnergy N hN Ω hΩmeas hΩbdd hΩvol x hx).2

-- The three summands are top-level terms: the energy has the form `(A - B) + C / 2`.
example (N : ℕ) (hN : 0 < N) (Ω : Set ℝ³) (hΩmeas : MeasurableSet Ω)
    (hΩbdd : Bornology.IsBounded Ω) (hΩvol : (volume Ω).toReal = N) (x : Fin N → ℝ³)
    (hx : Function.Injective x) (A B C : ℝ)
    (hA : A = ∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
    (hB : B = ∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹)
    (hC : C = ∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)) :
    (jelliumEnergy N hN Ω hΩmeas hΩbdd hΩvol x hx).1 = A - B + 1 / 2 * C := by
  rw [(jelliumEnergy N hN Ω hΩmeas hΩbdd hΩvol x hx).2, hA, hB, hC]

-- With two points, the pair term is the reciprocal of their distance.
example (Ω : Set ℝ³) (hΩmeas : MeasurableSet Ω) (hΩbdd : Bornology.IsBounded Ω)
    (hΩvol : (volume Ω).toReal = 2) (x : Fin 2 → ℝ³) (hx : Function.Injective x) :
    (jelliumEnergy 2 two_pos Ω hΩmeas hΩbdd (by exact_mod_cast hΩvol) x hx).1 =
      ‖x 0 - x 1‖⁻¹ - ((∫ y in Ω, ‖x 0 - y‖⁻¹) + ∫ y in Ω, ‖x 1 - y‖⁻¹)
        + 1 / 2 * ∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹) := by
  rw [(jelliumEnergy 2 two_pos Ω hΩmeas hΩbdd _ x hx).2]
  simp [Fin.sum_univ_two]

-- The unit cube of `ℝ³`.
private def unitCube : Set ℝ³ := WithLp.ofLp ⁻¹' Set.Icc 0 1

private theorem measurableSet_unitCube : MeasurableSet unitCube :=
  (PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_Icc

private theorem isBounded_unitCube : Bornology.IsBounded unitCube :=
  (PiLp.antilipschitzWith_ofLp 2 fun _ : Fin 3 => ℝ).isBounded_preimage
    (Metric.isBounded_Icc 0 1)

private theorem volume_unitCube : (volume unitCube).toReal = (1 : ℕ) := by
  rw [unitCube, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal zero_le_one]
  simp

-- The hypotheses can all hold: one point at the origin and the unit cube as background.
example : (jelliumEnergy 1 one_pos unitCube measurableSet_unitCube isBounded_unitCube
    volume_unitCube (fun _ => 0) (Function.injective_of_subsingleton _)).1 =
      -(∫ y in unitCube, ‖(0 : ℝ³) - y‖⁻¹)
        + 1 / 2 * ∫ y in unitCube, (∫ z in unitCube, ‖y - z‖⁻¹) := by
  rw [(jelliumEnergy 1 one_pos unitCube measurableSet_unitCube isBounded_unitCube
    volume_unitCube _ _).2]
  simp

end MathlibExtTest.Geometry.FiniteClassicalCoulombJelliumEnergy
