/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.QuantumInformation.Finite.SingleQubitEuler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Boundary and sign checks for single-qubit Euler rotations -/

open MathlibExt.QuantumInformation.SingleQubitEuler Matrix
open scoped Matrix Real

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

-- A vanishing upper-right entry: no rotation and no phase give the identity.
example : rotationZ 0 * rotationY 0 * rotationZ 0 = (1 : Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, rotationY, Matrix.mul_apply, Fin.sum_univ_two]

-- A vanishing upper-left entry: the top-right entry is +1, not -1.
private lemma rotationY_pi : rotationY π = !![(0 : ℂ), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationY]

-- The upper-left entry has positive imaginary part in this convention.
private lemma rotationZ_pi : rotationZ π = !![Complex.I, 0; 0, -Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, Complex.exp_pi_div_two_mul_I, Complex.ofReal_div]

-- The nontrivial central element of SU(2) still admits a phase-free factorization.
example : rotationZ (2 * π) * rotationY 0 * rotationZ 0 = -(1 : Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, rotationY, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_pi_mul_I,
      show 2 * π / 2 = π by ring]

-- At unequal outer angles the order of the two z rotations matters.
example : rotationZ π * rotationY π * rotationZ 0 = Complex.I • bitFlip := by
  rw [rotationZ_pi, rotationY_pi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, bitFlip, Matrix.mul_apply, Fin.sum_univ_two]

-- Every phase-free product has determinant one, regardless of the angles.
private lemma det_zyz (a t b : ℝ) : (rotationZ a * rotationY t * rotationZ b).det = 1 := by
  have hz (x : ℝ) : (rotationZ x).det = 1 := by
    simp [rotationZ, Matrix.det_fin_two_of]
  have hy : (rotationY t).det = 1 := by
    simp [rotationY, Matrix.det_fin_two_of, sub_neg_eq_add, ← pow_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  simp [Matrix.det_mul, hz, hy]

-- The scalar iI is realized by a phase, but cannot be any phase-free rotation product.
example : phase (π / 2) = Complex.I • (1 : Mat₂) ∧
    ¬ ∃ α θ β : ℝ, Complex.I • (1 : Mat₂) = rotationZ α * rotationY θ * rotationZ β := by
  constructor
  · simp [phase, Complex.exp_pi_div_two_mul_I]
  · rintro ⟨α, θ, β, h⟩
    have hd := congrArg Matrix.det h
    rw [det_zyz] at hd
    norm_num [Complex.I_sq] at hd

-- This is an actual U(2) input to the first clause, not just a matrix outside SU(2).
example : ∃ δ α θ β : ℝ, Complex.I • (1 : Mat₂) =
    phase δ * rotationZ α * rotationY θ * rotationZ β := by
  apply euler_decomposition.1
  rw [mem_unitaryGroup_iff, star_smul, star_one]
  simp [smul_smul]

-- The anti-diagonal endpoint is an actual SU(2) input to the second clause.
example : ∃ α θ β : ℝ, !![(0 : ℂ), 1; -1, 0] = rotationZ α * rotationY θ * rotationZ β := by
  apply euler_decomposition.2.1
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two_of]

-- An interior angle: both entries of the first row are nonzero, with opposite z phases.
example : let r : ℂ := ↑(Real.sqrt 2 / 2)
    rotationY (π / 2) * rotationZ π =
      !![r * Complex.I, -(r * Complex.I); -(r * Complex.I), -(r * Complex.I)] := by
  rw [rotationZ_pi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationY, Matrix.mul_apply, Fin.sum_univ_two, show π / 2 / 2 = π / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]

#print axioms MathlibExt.QuantumInformation.SingleQubitEuler.euler_decomposition
