/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMonotone
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete power and spectral radius computations for nonnegative real matrices. -/

open Matrix
open scoped ENNReal

local notation "D" => (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "E" => (!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "N" => (!![0, 4; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "W" => (!![0, 4; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "radius" => fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
  spectralRadius ℂ (Matrix.map A (algebraMap ℝ ℂ))

private theorem power_zero (A : Matrix (Fin 2) (Fin 2) ℝ) : A ^ 0 = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

private theorem diagonal_squares : D ^ 2 = !![1, 0; 0, 4] ∧ E ^ 2 = !![4, 0; 0, 9] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem off_diagonal_squares : N ^ 2 = 0 ∧ W ^ 2 = !![4, 0; 0, 4] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

-- At exponent zero both powers are the identity; at exponent two the diagonal bound is strict.
example : D ^ 0 = E ^ 0 ∧ (D ^ 2) 1 1 < (E ^ 2) 1 1 := by
  rw [power_zero D, power_zero E, diagonal_squares.1, diagonal_squares.2]
  norm_num

-- The missing return edge in N makes its square zero; the return edge in W makes both diagonals 4.
example (i j : Fin 2) : (N ^ 2) i j ≤ (W ^ 2) i j := by
  rw [off_diagonal_squares.1, off_diagonal_squares.2]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem mem_spectrum_two {a b c d : ℝ} {z : ℂ} :
    z ∈ spectrum ℂ ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ↔
      (z - (a : ℂ)) * (z - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.sub_apply]

private theorem radius_of_spectrum_pair {A : Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ}
    (h : spectrum ℂ A = {z, w}) :
    spectralRadius ℂ A = (‖z‖₊ : ℝ≥0∞) ⊔ (‖w‖₊ : ℝ≥0∞) := by
  simp [spectralRadius_eq_of_unital, h, Set.mem_insert_iff, iSup_or, iSup_sup_eq, eNorm_eq_nnNorm]

private theorem radius_diagonal_pair (a d : ℝ) :
    radius (!![a, 0; 0, d]) = (‖(a : ℂ)‖₊ : ℝ≥0∞) ⊔ (‖(d : ℂ)‖₊ : ℝ≥0∞) := by
  apply radius_of_spectrum_pair
  ext z
  rw [mem_spectrum_two]
  simp [mul_eq_zero, sub_eq_zero]

-- The diagonal radii are the larger diagonal entries, not the sums or products.
example : radius D = 2 ∧ radius E = 3 := by
  rw [radius_diagonal_pair, radius_diagonal_pair]
  norm_num [Complex.nnNorm_ofNat, sup_eq_right]

-- The nonzero nilpotent N has spectrum {0}. The weighted swap W has spectrum {2, -2}, so its
-- radius is 2, not its largest entry or its largest row sum (both 4).
example : radius N = 0 ∧ radius W = 2 := by
  have hN : spectrum ℂ (Matrix.map N (algebraMap ℝ ℂ)) = {(0 : ℂ), 0} := by
    ext z
    rw [mem_spectrum_two]
    simp [mul_eq_zero]
  have hW : spectrum ℂ (Matrix.map W (algebraMap ℝ ℂ)) = {(2 : ℂ), -2} := by
    ext z
    have hfactor : z * z - 4 = (z - 2) * (z - (-2)) := by ring
    rw [mem_spectrum_two]
    simp [hfactor, mul_eq_zero, sub_eq_zero, eq_neg_iff_add_eq_zero]
  simp only [radius_of_spectrum_pair hN, radius_of_spectrum_pair hW]
  norm_num [Complex.nnNorm_ofNat]

-- The zero-dimensional matrix has empty spectrum, so its radius is zero even for the identity.
example : spectralRadius ℂ ((1 : Matrix (Fin 0) (Fin 0) ℝ).map (algebraMap ℝ ℂ)) = 0 := by
  simp

-- Client: both conclusions are available for a reducible, nonsymmetric lower matrix.
example : (∀ (k : ℕ) i j, (N ^ k) i j ≤ (W ^ k) i j) ∧ radius N ≤ radius W := by
  apply Matrix.powers_le_and_spectralRadius_le_of_nonneg
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num

-- Client: equality of the matrices is allowed, including in dimension zero.
example :
    spectralRadius ℂ ((1 : Matrix (Fin 0) (Fin 0) ℝ).map (algebraMap ℝ ℂ)) ≤
      spectralRadius ℂ ((1 : Matrix (Fin 0) (Fin 0) ℝ).map (algebraMap ℝ ℂ)) :=
  (Matrix.powers_le_and_spectralRadius_le_of_nonneg (fun i _ => i.elim0)
    (fun _ _ => le_rfl)).2
