/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SignConditionOneHadamard
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Hadamard equality case of the minimum condition number -/

open Matrix.SignConditionNumber
open scoped Matrix

-- The order-two Sylvester matrix witnesses equality.
example : minimumConditionNumber ⟨2, by decide⟩ = 1 := by
  apply (minimumConditionNumber_eq_one_iff_exists_isHadamard 2 (by decide)).mpr
  let H : SignMatrix 2 := fun i j => decide (i = 1 ∧ j = 1)
  refine ⟨H, Matrix.IsHadamard.of_mul_conjTranspose (fun i j =>
    Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (H.realize_entries i j)) ?_ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, SignMatrix.realize, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · exact IsRegular.of_ne_zero (by norm_num)

-- In order three, orthogonality of the first two rows would express zero as a sum of three signs.
example : 1 < minimumConditionNumber ⟨3, by decide⟩ := by
  apply lt_of_le_of_ne (one_le_minimumConditionNumber _) (Ne.symm ?_)
  intro he
  obtain ⟨H, hH⟩ := (minimumConditionNumber_eq_one_iff_exists_isHadamard 3 (by decide)).mp he
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hH.mul_conjTranspose
  let s := fun j : Fin 3 => H.realize 0 j * H.realize 1 j
  have hs (j : Fin 3) : s j = 1 ∨ s j = -1 := by
    rcases H.realize_entries 0 j with hp | hp <;> rcases H.realize_entries 1 j with hq | hq <;>
      simp [s, hp, hq]
  have ht : s 0 + s 1 + s 2 = 0 := by
    simpa [s, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  rcases hs 0 with h₀ | h₀ <;> rcases hs 1 with h₁ | h₁ <;> rcases hs 2 with h₂ | h₂ <;>
    norm_num [h₀, h₁, h₂] at ht
