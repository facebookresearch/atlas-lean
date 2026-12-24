/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.WalkContractionResidual
import Mathlib.Data.Fin.VecNotation

/-! # A loopless triangle and the endpoint parameters -/

namespace WalkContractionResidualTests

open Matrix Finset MathlibExt.Combinatorics.SpectralExpander

private abbrev V := Fin 3
private noncomputable def walk : Matrix V V ℝ := fun i j ↦ if i = j then 0 else 1 / 2

private lemma regular : walk ∈ doublyStochastic ℝ V := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [walk]; split_ifs <;> norm_num
  · fin_cases i <;> norm_num [walk, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [walk, Fin.sum_univ_three]

-- On every centered vector the walk acts as -1/2, not +1/2.
private lemma half : IsSpectralBound walk (1 / 2) := by
  intro x hx
  rw [Fin.sum_univ_three] at hx
  have h : walk *ᵥ x = (-1 / 2 : ℝ) • x := by
    funext i; fin_cases i <;> simp [walk, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  rw [h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith

-- The nonexpansive residual exists, but no choice of residual makes this a random walk:
-- every residual has a negative diagonal entry -1/3, hence cannot be doubly stochastic.
example : ∃ E : Matrix V V ℝ, walk = (1 - 1 / 2 : ℝ) • uniformWalk V + (1 / 2 : ℝ) • E ∧
    (∀ x, (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ x ⬝ᵥ x) ∧ E 0 0 = -1 / 3 ∧ E ∉ doublyStochastic ℝ V := by
  obtain ⟨E, hE, h⟩ := (spectralBound_iff_residual regular (by norm_num : 0 ≤ (1 / 2 : ℝ))).mp half
  have hr := residual_stochastic_iff regular (by norm_num : 0 < (1 / 2 : ℝ)) hE
  have hdiag : E 0 0 = -1 / 3 := by rw [hr.1]; norm_num [walk, uniformWalk]
  refine ⟨E, hE, h, hdiag, fun hst ↦ ?_⟩
  have hz := hst.1 (0 : V) 0
  linarith

-- At zero, precisely the uniform averaging matrix can have the centered bound.
example (M : Matrix V V ℝ) (hm : M ∈ doublyStochastic ℝ V) :
    IsSpectralBound M 0 ↔ M = uniformWalk V := by
  rw [spectralBound_iff_residual hm (by norm_num : (0 : ℝ) ≤ 0)]
  constructor
  · rintro ⟨E, h, _⟩; simpa using h
  · intro h; exact ⟨1, by simpa using h, fun x ↦ by simp⟩

-- At one, the decomposition is nondegenerate: E = M, even though the J coefficient vanishes.
example (M : Matrix V V ℝ) (hm : M ∈ doublyStochastic ℝ V) :
    IsSpectralBound M 1 ↔ ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ x := by
  rw [spectralBound_iff_residual hm (by norm_num : (0 : ℝ) ≤ 1)]
  simp

end WalkContractionResidualTests
