/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PerturbedLaplacianInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for inverse entries of perturbed Laplacians -/

open Matrix ProbabilityTheory MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.PerturbedLaplacianInverseWanted

-- There need not be any original vertex, but the extension must still exist.
example : ∃ K, IsPerturbationExtension (0 : Matrix (Fin 0) (Fin 0) ℝ) K := by
  have rate : IsRateMatrix (0 : Matrix (Fin 0) (Fin 0) ℝ)ᵀ :=
    ⟨fun {i} => i.elim0, fun i => i.elim0⟩
  exact ((inverse_nonpos 0 0 0 rate (fun i => i.elim0) (Subsingleton.elim ..)
    (Subsingleton.elim (0 : Matrix (Fin 0) (Fin 0) ℝ) 1 ▸ isUnit_one)).2 (fun i => i.elim0)).1

-- For a disconnected two-state graph, an off-diagonal inverse entry is exactly zero.
example : let P : Matrix (Fin 2) (Fin 2) ℝ := -1
    (∀ i j, P⁻¹ i j ≤ 0) ∧ P⁻¹ 0 1 = 0 := by
  dsimp only
  have rate : IsRateMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
    ⟨fun {_ _} _ => le_rfl, by simp⟩
  refine ⟨(inverse_nonpos 0 (-1) 1 rate (fun _ => zero_le_one) (by simp) (by simp)).1, ?_⟩
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = -1 := inv_eq_left_inv (by simp)
  simp [h]

-- The (1,0) inverse entry is -2/3, whereas the transposed entry is -1.
-- The same extension must give both values, even with different completions.
example : let P : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 3; 2, -3]
    ∃ K H G, IsPerturbationExtension P K ∧ IsCofactorCompletion P 1 0 H ∧
      IsCofactorCompletion P 0 1 G ∧
      -(treeWeight Hᵀ 1) / treeWeight Kᵀ none = -2 / 3 ∧
      -(treeWeight Gᵀ 0) / treeWeight Kᵀ none = -1 := by
  intro P
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 3; 2, -3]
  let δ : Fin 2 → ℝ := ![1, 0]
  have rate : IsRateMatrix Lᵀ := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [L] at *
    · intro i
      fin_cases i <;> norm_num [L, Fin.sum_univ_two]
  have irr : IsIrreducible Lᵀ := by
    intro i j
    by_cases h : i = j
    · subst j; exact .refl
    · refine .single ⟨h, ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num [L] at *
  have unit : IsUnit P := P.isUnit_iff_isUnit_det.mpr (by norm_num [P, det_fin_two])
  have eqP : P = L - diagonal δ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, L, δ, diagonal_apply]
  obtain ⟨⟨K, hk⟩, entries⟩ := (inverse_nonpos L P δ rate
    (by intro i; fin_cases i <;> norm_num [δ]) eqP unit).2 irr
  obtain ⟨⟨H, hH⟩, _, h10⟩ := entries 1 0
  obtain ⟨⟨G, hG⟩, _, h01⟩ := entries 0 1
  refine ⟨K, H, G, hk, hH, hG, ?_, ?_⟩
  · rw [← h10 H K hH hk]
    norm_num [P, inv_def, det_fin_two, adjugate_fin_two, Ring.inverse_eq_inv]
  · rw [← h01 G K hG hk]
    norm_num [P, inv_def, det_fin_two, adjugate_fin_two, Ring.inverse_eq_inv]
