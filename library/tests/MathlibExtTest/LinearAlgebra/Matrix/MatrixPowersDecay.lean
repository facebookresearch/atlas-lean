/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MatrixPowersDecay

/-! # Regression tests for the spectral-radius criterion for matrix power decay -/

open Filter
open scoped BigOperators Matrix.Norms.Operator Topology

example : Tendsto (fun n : ℕ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) ^ n) atTop (𝓝 0) :=
  (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr (by
    rw [spectrum.spectralRadius_zero]
    exact zero_lt_one)

-- The criterion also applies in dimension zero.
example : Tendsto (fun n : ℕ ↦ (0 : Matrix (Fin 0) (Fin 0) ℂ) ^ n) atTop (𝓝 0) :=
  (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr (by
    rw [spectrum.spectralRadius_zero]
    exact zero_lt_one)

example : spectralRadius ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 ∧
    ¬ Tendsto (fun n : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ n) atTop (𝓝 0) := by
  have hρ : spectralRadius ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := spectrum.spectralRadius_one
  refine ⟨hρ, fun h ↦ ?_⟩
  have hlt := (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp h
  rw [hρ] at hlt
  exact (lt_irrefl _) hlt

/-- With `false` first, this is the matrix with only a `1` in the upper right entry. -/
private noncomputable def squareZeroMatrix : Matrix Bool Bool ℂ :=
  fun i j ↦ if i = false ∧ j = true then 1 else 0

private theorem squareZeroMatrix_sq : squareZeroMatrix ^ 2 = 0 := by
  rw [pow_two]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change (∑ k : Bool, squareZeroMatrix i k * squareZeroMatrix k j) = 0
  apply Finset.sum_eq_zero
  intro k _
  cases k <;> simp [squareZeroMatrix]

-- The strict bound is on the spectral radius, not on the norm of the matrix itself.
example : 1 ≤ ‖squareZeroMatrix‖ ∧
    Tendsto (fun n : ℕ ↦ squareZeroMatrix ^ n) atTop (𝓝 0) ∧
    spectralRadius ℂ squareZeroMatrix < 1 := by
  have hnorm : 1 ≤ ‖squareZeroMatrix‖ := by
    simpa [squareZeroMatrix] using Matrix.norm_apply_le_linfty_opNorm squareZeroMatrix false true
  have hdecay : Tendsto (fun n : ℕ ↦ squareZeroMatrix ^ n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    calc
      0 = squareZeroMatrix ^ (n - 2) * squareZeroMatrix ^ 2 := by simp [squareZeroMatrix_sq]
      _ = squareZeroMatrix ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  exact ⟨hnorm, hdecay, (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp hdecay⟩
