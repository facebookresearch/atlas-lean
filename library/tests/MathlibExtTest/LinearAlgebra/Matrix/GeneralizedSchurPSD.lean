/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GeneralizedSchurPSD
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the singular Schur-complement criterion -/

open Matrix LinearMap

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private abbrev A : M := !![1, 1; 1, 1]
private noncomputable abbrev P : M := !![1 / 4, 1 / 4; 1 / 4, 1 / 4]

private lemma pivotPSD : A.PosSemidef := by
  have eq : A = gram ℝ (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  rw [eq]; exact posSemidef_gram ..

private lemma pivotInverse : A.moorePenrose = P := by
  symm; apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [A, P, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply]

-- The singular, nondiagonal pivot has range span(1,1). Even an arbitrarily large
-- lower-right entry cannot repair a cross column outside that line.
example (b d c : ℝ) : let B : Matrix (Fin 2) (Fin 1) ℝ := !![b; d]
    (fromBlocks A B Bᵀ !![c]).PosSemidef ↔ b = d ∧ b ^ 2 ≤ c := by
  intro B
  rw [posSemidef_fromBlocks_iff_range_le_schur, and_iff_right pivotPSD, pivotInverse]
  have range_iff : range B.mulVecLin ≤ range A.mulVecLin ↔ b = d := by
    constructor
    · intro h
      obtain ⟨v, hv⟩ := h (mem_range_self B.mulVecLin (fun _ ↦ 1))
      have h₀ := congrFun hv 0; have h₁ := congrFun hv 1
      simp [A, B, mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
      linarith
    · intro eq; rintro _ ⟨v, rfl⟩; refine ⟨![b * v 0, 0], ?_⟩
      funext i; fin_cases i <;> simp [A, B, eq, mulVec, dotProduct, Fin.sum_univ_two]
  rw [range_iff]; apply and_congr_right; intro eq
  have hmat : !![c] - Bᵀ * P * B = diagonal (fun _ : Fin 1 ↦ c - b ^ 2) := by
    ext i j; fin_cases i; fin_cases j
    simp [B, P, ← eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hmat, posSemidef_diagonal_iff]; simp [sub_nonneg]

-- Both PSD tests without compatibility would pass here: the pivot and generalized
-- Schur complement are both zero, but the full block matrix is indefinite.
example : let Z := (0 : Matrix (Fin 1) (Fin 1) ℝ)
    let B := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Z - Bᵀ * Z.moorePenrose * B).PosSemidef ∧ ¬(fromBlocks Z B Bᵀ Z).PosSemidef := by
  intro Z B
  constructor
  · simpa [Z] using (PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef)
  · intro h
    have hr := ((posSemidef_fromBlocks_iff_range_le_schur Z B Z).mp h).2.1
    obtain ⟨v, hv⟩ := hr (mem_range_self B.mulVecLin (fun _ ↦ 1))
    have := congrFun hv 0; norm_num [Z, B] at this
