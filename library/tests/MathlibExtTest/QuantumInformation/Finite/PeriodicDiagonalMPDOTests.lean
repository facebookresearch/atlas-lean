/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.PeriodicDiagonalMPDO
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for periodic diagonal matrix product density operators -/

open MathlibExt.QuantumInformation.Finite
open scoped ComplexOrder

private noncomputable def pairMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 1; 0, 0], !![0, 0; 1, 0]]

-- In word order 00, 01, 10, 11 the traces are 1, 1, 1, 0: the first matrix is
-- idempotent, the mixed products each have one unit diagonal entry, and the second squares to zero.
private theorem pairTrace (a b : Fin 2) :
    Matrix.trace (pairMatrices a * pairMatrices b) = if a = 1 ∧ b = 1 then 0 else 1 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pairMatrices, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pairMPDO :
    periodicDiagonalMPDO (L := 2) pairMatrices =
      Matrix.diagonal (fun w ↦ if w 0 = 1 ∧ w 1 = 1 then 0 else 1) := by
  ext u v
  rw [periodicDiagonalMPDO_apply, Matrix.diagonal_apply]
  by_cases h : u = v
  · simp only [ite_eq_left h]
    change Matrix.trace (pairMatrices (u 0) * (pairMatrices (u 1) * 1)) = _
    rw [mul_one, pairTrace]
  · simp only [ite_eq_right h]

-- Check positivity of the independently specified diagonal, including its zero entry.
example : (periodicDiagonalMPDO (L := 2) pairMatrices).PosSemidef := by
  rw [pairMPDO, Matrix.posSemidef_diagonal_iff]
  intro w
  split_ifs <;> norm_num [Complex.nonneg_iff]

private noncomputable def orderMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0]]

-- E₀₁ E₁₀ E₀₀ = E₀₀, while E₀₁ E₀₀ E₁₀ = 0. Two sites alone cannot detect
-- reversal of the factors, because the trace of a two-factor product is cyclic.
example :
    let ρ := periodicDiagonalMPDO (L := 3) orderMatrices
    ρ ![0, 1, 2] ![0, 1, 2] = 1 ∧ ρ ![0, 2, 1] ![0, 2, 1] = 0 := by
  dsimp only
  constructor <;> rw [periodicDiagonalMPDO_apply, ite_eq_left rfl]
  · change Matrix.trace (orderMatrices 0 * (orderMatrices 1 * (orderMatrices 2 * 1))) = 1
    norm_num [orderMatrices, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · change Matrix.trace (orderMatrices 0 * (orderMatrices 2 * (orderMatrices 1 * 1))) = 0
    norm_num [orderMatrices, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def scalarMatrices (z : ℂ) : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ ↦ !![z]

-- In the smallest allowed dimensions, the sole entry is just the input scalar, without any
-- normalization, real-part projection, or absolute value.
example (z : ℂ) :
    periodicDiagonalMPDO (L := 1) (scalarMatrices z) (fun _ ↦ 0) (fun _ ↦ 0) = z := by
  rw [periodicDiagonalMPDO_apply, ite_eq_left rfl]
  simp [List.ofFn_succ, Matrix.trace, scalarMatrices]

-- A client of the characterization: the sole word has trace -1, respectively i.
example : ¬ (periodicDiagonalMPDO (L := 1) (scalarMatrices (-1))).PosSemidef := by
  rw [periodicDiagonalMPDO_posSemidef_iff]
  intro h
  have hw := h (fun _ ↦ 0)
  norm_num [List.ofFn_succ, Matrix.trace, scalarMatrices] at hw

example : ¬ (periodicDiagonalMPDO (L := 1) (scalarMatrices Complex.I)).PosSemidef := by
  rw [periodicDiagonalMPDO_posSemidef_iff]
  intro h
  have hw := h (fun _ ↦ 0)
  norm_num [List.ofFn_succ, Matrix.trace, scalarMatrices] at hw
