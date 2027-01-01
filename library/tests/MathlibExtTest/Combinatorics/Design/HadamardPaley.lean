/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Design.HadamardPaley

/-! # Tests for Paley matrices, normalization and the Hadamard design parameters -/

open MathlibExt.Hadamard Matrix

private instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

-- The two orientations of a nonzero difference give opposite entries modulo three.
example : jacobsthal (ZMod 3) 0 1 = 1 ∧ jacobsthal (ZMod 3) 1 0 = -1 := by
  simp only [jacobsthal_apply]
  decide

example : paley (ZMod 3) none (some 0) = 1 ∧ paley (ZMod 3) (some 0) (some 0) = -1 := by
  simp [paley_eq_border, border_apply, jacobsthal_apply]

example : (paley (ZMod 7)).IsHadamard := by
  apply isHadamard_paley
  · rw [ZMod.ringChar_zmod_n]; decide
  · rw [ZMod.card]

example : ∃ H : Matrix (Fin 12) (Fin 12) ℤ, H.IsHadamard := by
  have h := exists_isHadamard_succ (ZMod 11) (by rw [ZMod.ringChar_zmod_n]; decide)
    (by rw [ZMod.card])
  rw [ZMod.card] at h
  exact h

-- The smallest design has three singleton blocks. Its complemented incidence matrix fails.
example : (border ((2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) -
    Matrix.of fun _ _ ↦ 1)).IsHadamard := by
  apply (isHadamard_iff_design (t := 1) (by decide) (by decide) _).mpr
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]
  · simp

example : ¬(border (Matrix.of (fun _ _ ↦ 1) - (2 : ℤ) •
    (1 : Matrix (Fin 3) (Fin 3) ℤ))).IsHadamard := by
  intro h
  have hs := (design_of_isHadamard (t := 1) (by decide) (by decide) h).2.2.1 0
  simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hs
  norm_num [Fin.sum_univ_succ, Matrix.one_apply] at hs

-- A globally negated Paley matrix is a non-normalized input.
example : ∃ C : Matrix (ZMod 7) (ZMod 7) ℤ, (border C).IsHadamard := by
  have h := isHadamard_paley (ZMod 7) (by rw [ZMod.ringChar_zmod_n]; decide)
    (by rw [ZMod.card])
  obtain ⟨_, _, _, _, C, _, hC⟩ := exists_normalization h.neg
  exact ⟨C, hC⟩
