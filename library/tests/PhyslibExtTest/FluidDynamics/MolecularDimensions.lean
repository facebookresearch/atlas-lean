/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.MolecularDimensions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests for the molecular-dimensions inverse problem -/

open MolecularDimensions

/-- Normalized measurements whose original-coefficient solution is `(a, N) = (1, 1)`;
the stipulated volume fraction is `1/100`. -/
private noncomputable def sample : Measurements where
  gasConstant := 6 * Real.pi
  temperature := 1
  viscosity := 1
  diffusivity := 1
  molarMass := 1
  concentration := 3 / (400 * Real.pi)
  increment := 1 / 100
  gasConstant_pos := by positivity
  temperature_pos := by norm_num
  viscosity_pos := by norm_num
  diffusivity_pos := by norm_num
  molarMass_pos := by norm_num
  concentration_pos := by positivity
  increment_pos := by norm_num

private theorem sample_fits : Fits sample 1 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · dsimp [sample]
    field_simp [ne_of_gt Real.pi_pos]
    norm_num
  · dsimp [sample]
    field_simp [ne_of_gt Real.pi_pos]

private theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem sample_radius : inferredRadius sample 1 = 1 :=
  ((fits_iff_inferred sample (by norm_num)).mp sample_fits).1.symm

private theorem sample_count : inferredAvogadro sample 1 = 1 :=
  ((fits_iff_inferred sample (by norm_num)).mp sample_fits).2.symm

example : ∃! pair : ℝ × ℝ, Fits sample 1 pair.1 pair.2 :=
  existsUnique_fit sample (by norm_num)

example : inferredRadius sample 4 = 1 / 2 := by
  simpa [sample_radius, sqrt_four] using
    inferredRadius_mul sample (β := 1) (k := 4) (by norm_num) (by norm_num)

example : inferredAvogadro sample 4 = 2 := by
  simpa [sample_count, sqrt_four] using
    inferredAvogadro_mul sample (β := 1) (k := 4) (by norm_num) (by norm_num)

example : inferredAvogadro sample (5 / 2) = Real.sqrt (5 / 2) := by
  simpa [sample_count] using correctedAvogadro sample

example (a N : ℝ) : ¬ Fits sample 0 a N := not_fits_zero_coefficient sample a N

example (a N : ℝ) : ¬ Fits sample (-1) a N := by
  rintro ⟨ha, hN, hv, _⟩
  have hvolume : 0 < (4 * Real.pi / 3) *
      (sample.concentration / sample.molarMass) * N * a ^ 3 := by
    dsimp [sample]
    positivity
  nlinarith [sample.increment_pos]

example (p : Measurements) : inferredRadius p (5 / 2) =
    Real.sqrt (3 * p.molarMass * p.increment /
      (10 * Real.pi * p.concentration * diffusionProduct p)) := by
  rw [inferredRadius_eq]
  congr 1
  congr 1
  ring

example (N : ℝ) : ¬ Fits sample 1 0 N := by
  rintro ⟨h, _⟩
  norm_num at h

example (a : ℝ) : ¬ Fits sample 1 a 0 := by
  rintro ⟨_, h, _⟩
  norm_num at h

example : ¬ Fits sample 1 (-1) (-1) := by
  rintro ⟨ha, _⟩
  norm_num at ha

-- Dropping positivity would admit this second solution of both raw equations.
example : sample.increment = 1 * (4 * Real.pi / 3) *
      (sample.concentration / sample.molarMass) * (-1) * (-1) ^ 3 ∧
    sample.diffusivity = sample.gasConstant * sample.temperature /
      (6 * Real.pi * sample.viscosity * (-1) * (-1)) := by
  constructor
  · convert sample_fits.2.2.1 using 1
    norm_num
  · simpa using sample_fits.2.2.2

example : ¬ Fits sample 1 1 2 := by
  intro h
  have heq := ((fits_iff_inferred sample (by norm_num)).mp h).2
  rw [sample_count] at heq
  norm_num at heq

private lemma viscosityProduct_zero (p : Measurements) : viscosityProduct p 0 = 0 := by
  simp [viscosityProduct]

private lemma viscosityProduct_negative (p : Measurements) {β : ℝ} (hβ : β < 0) :
    viscosityProduct p β < 0 := by
  unfold viscosityProduct
  exact div_neg_of_pos_of_neg
    (mul_pos (mul_pos (by norm_num) p.molarMass_pos) p.increment_pos)
    (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) Real.pi_pos) hβ) p.concentration_pos)

private lemma nonpositive_coefficient_boundary (p : Measurements) {β : ℝ} (hβ : β ≤ 0) :
    viscosityProduct p β ≤ 0 ∧ inferredRadius p β = 0 ∧ inferredAvogadro p β = 0 := by
  have hp : viscosityProduct p β ≤ 0 := by
    unfold viscosityProduct
    exact div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) p.molarMass_pos.le) p.increment_pos.le)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) Real.pi_pos.le) hβ) p.concentration_pos.le)
  have hr : inferredRadius p β = 0 :=
    Real.sqrt_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hp (diffusionProduct_pos p).le)
  exact ⟨hp, hr, by simp [inferredAvogadro, hr]⟩

#print axioms viscosityProduct_zero
#print axioms viscosityProduct_negative
#print axioms nonpositive_coefficient_boundary
#print axioms MolecularDimensions.fits_iff_products
#print axioms MolecularDimensions.inferred_fits
#print axioms MolecularDimensions.fits_iff_inferred
#print axioms MolecularDimensions.existsUnique_fit
#print axioms MolecularDimensions.inferredRadius_eq
#print axioms MolecularDimensions.inferredRadius_mul
#print axioms MolecularDimensions.inferredAvogadro_mul
#print axioms MolecularDimensions.correctedAvogadro
#print axioms MolecularDimensions.not_fits_zero_coefficient
