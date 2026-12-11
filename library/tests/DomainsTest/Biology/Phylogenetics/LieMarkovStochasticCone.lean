/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LieMarkovStochasticCone
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the column convention and stochastic-basis criterion -/

@[expose] public section

open Matrix Phylogenetics.LieMarkov

private def jump : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 1, 0]

-- One jump from state 0 to state 1. Its columns sum to zero, but its rows do not.
example : jump ∈ stochasticCone ⊤ := by
  refine mem_stochasticCone.mpr ⟨Submodule.mem_top, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [jump, Matrix.transpose_apply] at *
  · intro i
    fin_cases i <;> norm_num [jump, Fin.sum_univ_two, Matrix.transpose_apply]

-- Negation keeps the column sums but reverses the sign of the off-diagonal rate.
example : -jump ∉ stochasticCone ⊤ := by
  intro h
  have hneg := (mem_stochasticCone.mp h).2.nonneg_of_ne (show (0 : Fin 2) ≠ 1 by decide)
  norm_num [jump, Matrix.transpose_apply] at hneg

-- Transposition keeps every off-diagonal entry nonnegative but breaks the column sums.
example : jump.transpose ∉ stochasticCone ⊤ := by
  intro h
  have hc := (mem_stochasticCone.mp h).2.sum_row 0
  norm_num [jump, Fin.sum_univ_two] at hc

-- A nonzero complex rate subspace can have no nonzero stochastic point.
-- In this line, the two off-diagonal entries are always each other's negatives.
private def opposed : Matrix (Fin 2) (Fin 2) ℂ := !![-1, -1; 1, 1]

example : stochasticCone (ℂ ∙ opposed) = ⊥ := by
  apply le_antisymm _ bot_le
  intro Q hQ
  obtain ⟨hm, hp⟩ := mem_stochasticCone.mp hQ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).re) hc
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 0).re) hc
  have p01 := hp.nonneg_of_ne (show (1 : Fin 2) ≠ 0 by decide)
  have p10 := hp.nonneg_of_ne (show (0 : Fin 2) ≠ 1 by decide)
  have s0 := hp.sum_row 0
  have s1 := hp.sum_row 1
  simp [opposed, Matrix.smul_apply, Matrix.map_apply] at h01 h10
  simp only [Matrix.transpose_apply, Fin.sum_univ_two] at p01 p10 s0 s1
  change Q = 0
  ext i j
  fin_cases i <;> fin_cases j
  · change Q 0 0 = 0
    linarith
  · change Q 0 1 = 0
    linarith
  · change Q 1 0 = 0
    linarith
  · change Q 1 1 = 0
    linarith

-- The zero model admits the empty stochastic basis, including on the empty state set.
example : HasStochasticBasis (⊥ : Submodule ℂ (Matrix (Fin 0) (Fin 0) ℂ)) := by
  exact ⟨∅, Set.empty_subset _, linearIndepOn_empty _ _, Submodule.span_empty⟩
