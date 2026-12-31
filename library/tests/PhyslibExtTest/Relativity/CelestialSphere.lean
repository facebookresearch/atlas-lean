/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.CelestialSphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinates and aberration on the celestial sphere

The poles, an imaginary coordinate and a diagonal boost test the sign and scale conventions.

## i. Overview

The map `ζ ↦ -1/ζ` sends the south pole to infinity. A ray along the positive second
spatial axis must have chart coordinate `i`. A spin transformation with diagonal entries
2 and 1/2 moves two opposite equatorial rays to a common positive latitude.

## ii. Key results

- The pole and equatorial chart values check both the projection pole and the sign of `y`.
- The Lorentz transformation supplied by `celestialSphere_mobius` changes an antipodal
  dot product from `-1` to `161/289`.

## iii. Table of contents

- A. The north pole and an imaginary coordinate
- B. Aberration of opposite equatorial rays

## iv. References

- `PhyslibExt.Relativity.CelestialSphere`. The examples are derived here.
-/

open Matrix LorentzGroup LorentzGroup.CelestialSphere
open scoped MatrixGroups

/-! ## A. The north pole and an imaginary coordinate -/

private lemma north_chart :
    chart ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_succ]⟩ =
      Projectivization.mk ℂ ![1, 0] (by
        intro h
        exact one_ne_zero (congrFun h 0)) := by
  apply chart_of_factor _ (1 / 2) (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [X, ray, vecMulVec_apply]

/-- A determinant-one representative of the inversion `ζ ↦ -1/ζ`. -/
private noncomputable def inversion : SL(2, ℂ) :=
  ⟨!![0, 1; -1, 0], by norm_num [det_fin_two]⟩

example :
    (inversion : PSL(2, ℂ)) • chart ⟨![0, 0, -1], by simp [dotProduct, Fin.sum_univ_succ]⟩ =
      chart ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_succ]⟩ := by
  have hs : chart ⟨![0, 0, -1], by simp [dotProduct, Fin.sum_univ_succ]⟩ =
      Projectivization.mk ℂ ![0, 1] (by
        intro h
        exact one_ne_zero (congrFun h 1)) := by
    apply chart_of_factor _ (1 / 2) (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [X, ray, vecMulVec_apply]
  rw [hs, north_chart, ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  change ![1, 0] = inversion.1 *ᵥ ![0, 1]
  funext i
  fin_cases i <;> simp [inversion, mulVec, dotProduct, Fin.sum_univ_succ]

example :
    chart ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_succ]⟩ =
      Projectivization.mk ℂ ![Complex.I, 1] (by
        intro h
        exact one_ne_zero (congrFun h 1)) := by
  apply chart_of_factor _ 1 one_pos
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [X, ray, vecMulVec_apply]

/-! ## B. Aberration of opposite equatorial rays -/

/-- The determinant-one lift of a boost along the positive third spatial axis. -/
private noncomputable def boost : SL(2, ℂ) :=
  ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

private lemma boost_event (s : ℝ) :
    boost.1 * X (ray ![s, 0, 0]) * boost.1ᴴ =
      X ((17 / 8 : ℝ) • ray ![8 * s / 17, 0, 15 / 17]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [X, ray, boost, Matrix.mul_apply, Fin.sum_univ_succ, Complex.star_def] <;> ring

example :
    ∃ L : restricted 3,
      L.1.1 *ᵥ ray ![1, 0, 0] = (17 / 8 : ℝ) • ray ![8 / 17, 0, 15 / 17] ∧
      direction L ![1, 0, 0] ⬝ᵥ direction L ![-1, 0, 0] = 161 / 289 := by
  obtain ⟨_, _, Λ, _, _, _, _, hX, _⟩ := celestialSphere_mobius
  have he (s : ℝ) :
      (Λ boost).1.1 *ᵥ ray ![s, 0, 0] = (17 / 8 : ℝ) • ray ![8 * s / 17, 0, 15 / 17] :=
    X_injective ((hX boost _).trans (boost_event s))
  refine ⟨Λ boost, ?_, ?_⟩
  · simpa using he 1
  · simp only [direction, he]
    norm_num [dotProduct, Fin.sum_univ_succ, ray]
