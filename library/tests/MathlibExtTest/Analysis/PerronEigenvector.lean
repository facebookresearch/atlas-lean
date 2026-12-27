/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PerronEigenvector
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Tests for nonnegative Perron eigenvectors on a nilpotent matrix and a periodic matrix. -/

open WantedExt.Analysis.PerronEigenvectorWanted
open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted
open scoped Matrix

local notation "N" => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "S" => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "ρ" => fun B : Matrix (Fin 2) (Fin 2) ℝ =>
  ENNReal.toReal (spectralRadius ℂ (toComplexMatrix B))

-- The nonzero nilpotent matrix has radius zero. Its Perron vector cannot be strictly positive.
example : ρ N = 0 ∧ ∃ u : Fin 2 → ℝ, 0 < u 0 ∧ u 1 = 0 ∧ N *ᵥ u = 0 := by
  obtain ⟨u, hu, hnonneg, heig⟩ := perron_eigenvector_nonneg N
    (fun i j => by fin_cases i <;> fin_cases j <;> simp)
  have h₀ : u 1 = ρ N * u 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have h₁ : 0 = ρ N * u 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
  have hu₀ : u 0 ≠ 0 := by
    intro h
    have h' : u 1 = 0 := by simpa [h] using h₀
    exact hu (funext fun i => by fin_cases i <;> assumption)
  have hr : ρ N = 0 := by
    rcases mul_eq_zero.mp h₁.symm with hr | h
    · exact hr
    · exact (mul_eq_zero.mp (h₀.symm.trans h)).resolve_right hu₀
  exact ⟨hr, u, (hnonneg 0).lt_of_ne' hu₀, by simpa [hr] using h₀, by simpa [hr] using heig⟩

-- The swap has eigenvalues ±1. Summing the coordinates of the Perron vector selects +1.
example : ρ S = 1 := by
  obtain ⟨u, hu, hnonneg, heig⟩ := perron_eigenvector_nonneg S
    (fun i j => by fin_cases i <;> fin_cases j <;> simp)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hsum : 0 < ∑ j, u j := Finset.sum_pos' (fun j _ => hnonneg j)
    ⟨i, Finset.mem_univ i, (hnonneg i).lt_of_ne' hi⟩
  apply mul_right_cancel₀ hsum.ne'
  have h := congrArg (fun v : Fin 2 → ℝ => ∑ j, v j) heig
  simpa [Fin.sum_univ_two, Matrix.mulVec, dotProduct, mul_add, add_comm] using h.symm
