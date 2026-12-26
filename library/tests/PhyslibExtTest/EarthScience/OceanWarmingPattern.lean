/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.OceanWarmingPattern
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two cells with unequal areas

The same linear flux map exhibits positive, signed and cancelling temperature contributions.

## i. Overview

The areas are 2 and 1. A unit perturbation of the first or second cell changes the
flux by 2 or 3 respectively, giving area-normalized sensitivities of 3 and 9.

## ii. Key results

The pattern `(1, 2)` gives a ratio of 6. For `(1, -1)` the mean change remains
positive but the ratio is −3. For `(1, -2)` only the numerator identity applies.

## iii. Table of contents

- A. A two-cell linear response
- B. Warming, mixed signs and zero mean change

## iv. References

- `PhyslibExt.EarthScience.OceanWarmingPattern`
-/

open PhyslibExt.EarthScience.OceanWarmingPattern

/-! ## A. A two-cell linear response -/

/-- Relative areas of the two ice-free cells. -/
private noncomputable def area : Fin 2 → ℝ := ![2, 1]

/-- Global flux perturbation for a given pair of temperature changes. -/
private noncomputable def flux : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ) • LinearMap.proj 0 + (3 : ℝ) • LinearMap.proj 1

private lemma area_pos (i : Fin 2) : 0 < area i := by
  fin_cases i <;> norm_num [area]

private lemma sensitivities (i : Fin 2) : localSensitivity area flux i = ![3, 9] i := by
  fin_cases i <;>
    norm_num [localSensitivity, flux, area, Pi.single_apply, Fin.sum_univ_two, smul_eq_mul]

/-! ## B. Warming, mixed signs and zero mean change -/

example (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∃ i, 0 < x i) :
    flux x / oceanMean area x ∈ Set.Icc 3 9 := by
  apply flux_per_mean_warming_mem_Icc area_pos flux x hx hw
  intro i
  rw [sensitivities]
  fin_cases i <;> norm_num [Set.mem_Icc]

example : flux ![1, 2] / oceanMean area ![1, 2] = 6 := by
  rw [flux_per_mean_warming area_pos flux ![1, 2] (by norm_num [area, Fin.sum_univ_two])]
  simp only [sensitivities]
  norm_num [area, Fin.sum_univ_two]

example : oceanMean area ![1, -1] = 1 / 3 ∧
    flux ![1, -1] / oceanMean area ![1, -1] = -3 := by
  constructor
  · norm_num [oceanMean, area, Fin.sum_univ_two]
  · rw [flux_per_mean_warming area_pos flux ![1, -1] (by norm_num [area, Fin.sum_univ_two])]
    simp only [sensitivities]
    norm_num [area, Fin.sum_univ_two]

example : oceanMean area ![1, -2] = 0 ∧
    ∑ i, localSensitivity area flux i * area i * (![1, -2] : Fin 2 → ℝ) i = -12 := by
  rw [flux_numerator (fun i => (area_pos i).ne') flux ![1, -2]]
  norm_num [oceanMean, area, flux, Fin.sum_univ_two, smul_eq_mul]
