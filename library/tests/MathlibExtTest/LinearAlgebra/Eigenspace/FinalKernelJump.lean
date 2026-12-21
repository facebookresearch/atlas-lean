/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.FinalKernelJump
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

open Module LinearMap

private abbrev V := Fin 3 → ℚ

private def shift : End ℚ V where
  toFun x := ![x 1, x 2, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

-- The final vector of a length-three rational Jordan chain distinguishes the last two kernels.
-- Applying the theorem recovers nilpotence and all four nullities, including k=0.
example : IsNilpotent shift ∧ ∀ k ≤ 3, finrank ℚ (ker (shift ^ k)) = k := by
  have hn : finrank ℚ V = 3 := finrank_fin_fun ℚ
  have hg : ker (shift ^ 2) ≠ ker (shift ^ 3) := by
    intro h
    let v : V := ![0, 0, 1]
    have hv : v ∈ ker (shift ^ 3) := by
      apply mem_ker.mpr; ext i; fin_cases i <;> rfl
    rw [← h] at hv
    have hf := congrFun (mem_ker.mp hv) 0
    exact one_ne_zero (α := ℚ) hf
  have hjump : ker (shift ^ (finrank ℚ V - 1)) ≠ ker (shift ^ finrank ℚ V) := by
    simpa [hn] using hg
  simpa [hn] using shift.isNilpotent_and_finrank_ker_pow_of_final_jump hjump

-- Nilpotence alone does not force unit jumps: the zero map on a plane has first nullity two.
example : let Z : End ℚ (Fin 2 → ℚ) := 0
    IsNilpotent Z ∧ finrank ℚ (ker Z) = 2 ∧ ker Z = ker (Z ^ 2) := by
  intro Z
  refine ⟨IsNilpotent.zero, ?_, by simp [Z]⟩
  change finrank ℚ (ker (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))) = 2
  rw [ker_zero, finrank_top, finrank_fin_fun]

-- One step earlier is insufficient: a two-vector chain with a fixed third coordinate.
private def mixed : End ℚ V where
  toFun x := ![x 1, 0, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

example : ker mixed ≠ ker (mixed ^ 2) ∧ ¬ IsNilpotent mixed := by
  constructor
  · intro he
    let v : V := ![0, 1, 0]
    have hv : v ∈ ker (mixed ^ 2) := by apply mem_ker.mpr; ext i; fin_cases i <;> rfl
    rw [← he] at hv
    exact one_ne_zero (α := ℚ) (congrFun (mem_ker.mp hv) 0)
  · rintro ⟨k, hk⟩
    let v : V := ![0, 0, 1]
    have hv (j : ℕ) : (mixed ^ j) v = v := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih]; ext i; fin_cases i <;> rfl
    have hz := hv k
    rw [hk] at hz
    exact zero_ne_one (α := ℚ) (congrFun hz 2)
