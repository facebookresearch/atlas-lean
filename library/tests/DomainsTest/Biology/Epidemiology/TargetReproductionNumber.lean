/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TargetReproductionNumber

/-!
# Tests for the target reproduction number

Witnesses: on two types, targeting the single entry `(0, 1)` keeps that entry of `K` and zeroes
the others; targeting every entry gives the reproduction number of `K`, and no entry gives `0`; for
`K = [[0, 2], [1, 1/2]]` the transfer matrix of the row of type `0` has the inverse
`[[1, 0], [2, 2]]` and the scalar type reproduction number of type `0` is `4`.
-/

open Domains.Biology.Epidemiology.HouseholdReproductionNumber (spectralRadiusReal)
open Domains.Biology.Epidemiology.TargetReproductionNumber

namespace TargetReproductionNumberTest

example : targetedPart !![(1 : ℝ), 2; 3, 4] {(0, 1)} 0 1 = 2 := by
  simp [targetedPart_apply]

example : targetedPart !![(1 : ℝ), 2; 3, 4] {(0, 1)} 0 0 = 0 := by
  simp [targetedPart_apply]

example : targetedPart !![(1 : ℝ), 2; 3, 4] {(0, 1)} 1 1 = 0 := by
  simp [targetedPart_apply]

example (K : Matrix (Fin 2) (Fin 2) ℝ) :
    targetReproductionNumber K Set.univ = spectralRadiusReal K :=
  targetReproductionNumber_univ K

example (K : Matrix (Fin 2) (Fin 2) ℝ) : targetReproductionNumber K ∅ = 0 :=
  targetReproductionNumber_empty K

/-- Targeting the row of type `0` of `K = [[0, 2], [1, 1/2]]`: `I - K + K_S = [[1, 0], [-1, 1/2]]`
has inverse `[[1, 0], [2, 2]]` and `K_S (I - K + K_S)⁻¹ = [[4, 4], [0, 0]]`. -/
example : (1 - !![(0 : ℝ), 2; 1, 1 / 2] +
    targetedPart !![(0 : ℝ), 2; 1, 1 / 2] {p | p.1 ∈ ({0} : Set (Fin 2))})⁻¹ =
      !![1, 0; 2, 2] := by
  have h : targetedPart !![(0 : ℝ), 2; 1, 1 / 2] {p | p.1 ∈ ({0} : Set (Fin 2))} =
      !![0, 2; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [targetedPart_apply]
  rw [h]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The scalar type reproduction number of type `0` is `4`: the `(0, 0)` entry of
`K (I - (I - e₀ e₀ᵀ) K)⁻¹ = [[4, 4], [2, 1]]`. -/
example : (!![(0 : ℝ), 2; 1, 1 / 2] * (1 - (1 - Matrix.single (0 : Fin 2) 0 (1 : ℝ)) *
    !![(0 : ℝ), 2; 1, 1 / 2])⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 4 := by
  have hW : (1 - (1 - Matrix.single (0 : Fin 2) 0 (1 : ℝ)) * !![(0 : ℝ), 2; 1, 1 / 2] :
      Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1, 0; 2, 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.one_apply] <;> norm_num
  rw [hW]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

end TargetReproductionNumberTest
