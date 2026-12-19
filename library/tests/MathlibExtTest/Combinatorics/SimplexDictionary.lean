/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimplexDictionary
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for an infeasible basis with no nonbasic variables and a degenerate pivot with a tie. -/

open Matrix MathlibExt.Combinatorics.SimplexDictionaryWanted

-- Even when the sole basic variable is negative, the dictionary returns the basic solution
-- and zero reduced costs.
example (c : Fin 1 → ℝ) :
    let D := simplexDictionary 1 1 le_rfl 1 ![-1] c (by simp) (Function.Embedding.refl _)
      (by change IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det; rw [det_one]; exact isUnit_one)
    ¬IsFeasibleBasis D.val.1 ∧ D.val.2.1 = ![-1] ∧ D.val.2.2 = 0 := by
  intro D
  obtain ⟨-, -, -, hon, -, hx, -, -, -, -, -, hc, -⟩ := D.property
  rw [one_mulVec] at hx
  refine ⟨?_, hx, funext hc⟩
  intro h
  have h0 : 0 ≤ D.val.1 0 := h 0
  rw [← hon, hx] at h0
  norm_num at h0

-- With zero right-hand side both ratios are zero. Either row may leave for column 2.
example (i : Fin 2) :
    let A := !![(1 : ℝ), 0, 1; 0, 1, 2]
    ∃ B' : Fin 2 ↪ Fin 3, B' i = 2 ∧ IsUnit (A.submatrix id B').det := by
  intro A
  let B : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
  have hM : A.submatrix id B = 1 := by
    ext r k
    fin_cases r <;> fin_cases k <;> simp [A, B]
  have hrank : A.rank = 2 := by
    apply A.rank_le_height.antisymm
    simpa [hM] using A.rank_submatrix_le id B
  let D := simplexDictionary 2 3 (hmn := by decide) A 0 ![0, 0, 1] (hfull := hrank) B
    (by simp [hM])
  obtain ⟨-, -, hb, -, -, -, -, -, -, -, hc, -, -, pivot⟩ := D.property
  have hzero : D.val.1 = 0 := by simpa using hb
  let j : ↥(Finset.univ.map B)ᶜ := ⟨2, by simp [B, Finset.mem_compl]⟩
  have hpos : 0 < D.val.2.2 j := by
    rw [hc, hM, transpose_one, inv_one, one_mulVec]
    norm_num [B, j, A, mulVec, dotProduct, Fin.sum_univ_two]
  have hd (k : Fin 2) : 0 < ((A.submatrix id B)⁻¹ *ᵥ fun r => A r j) k := by
    rw [hM, inv_one, one_mulVec]
    fin_cases k <;> norm_num [A, j]
  have hp := pivot (by rw [hzero]; exact le_rfl) j hpos ⟨i, hd i⟩
  obtain ⟨-, B', heq, -, -, hu⟩ := hp.2 i ⟨hd i, fun k _ => by simp [hzero]⟩
  exact ⟨B', heq, hu⟩
