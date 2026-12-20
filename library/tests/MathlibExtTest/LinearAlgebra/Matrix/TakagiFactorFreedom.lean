/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TakagiFactorFreedom
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix.TakagiFreedomTests

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- Every real orthogonal matrix, not just a sign diagonal, is a Takagi factor of the identity.
example (O : orthogonalGroup (Fin 2) ℝ) : let V := O.val.map Complex.ofRealHom
    V ∈ unitaryGroup (Fin 2) ℂ ∧ V * (1 : M 2) * Vᵀ = 1 := by
  intro V
  have eq : V * Vᵀ = 1 := by
    have h := congrArg Complex.ofRealHom.mapMatrix (show O.val * O.valᵀ = 1 from O.property.2)
    rw [map_mul, map_one] at h
    have ht : Vᵀ = Complex.ofRealHom.mapMatrix O.valᵀ := by ext; rfl
    rw [ht]; exact h
  have hr : Vᴴ = Vᵀ := by ext; simp [V]
  exact ⟨mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, hr, eq]), by simpa using eq⟩

-- The zero diagonal imposes no restriction on the given unitary.
example (V : unitaryGroup (Fin 2) ℂ) :
    ∃! B : TakagiBlocks (fun _ : Fin 2 => 0), V.val = B.matrix := by
  have h := (takagiFactor_iff_unique_blocks (fun _ : Fin 2 => 0) (by simp) 1 V.val).mp
    ⟨V.property, by simp⟩
  simpa using h

-- With distinct positive entries, exactly the four independent sign choices remain.
example (U V : unitaryGroup (Fin 2) ℂ) : let D := diagonal ![(2 : ℂ), 1]
    V.val * D * V.valᵀ = U.val * D * U.valᵀ ↔ ∃ s : Fin 2 → ℂ,
      (∀ i, s i = 1 ∨ s i = -1) ∧ V.val = U.val * diagonal s := by
  have hp (i : Fin 2) : 0 < ![(2 : ℝ), 1] i := by fin_cases i <;> norm_num
  have hi : Function.Injective ![(2 : ℝ), 1] := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  exact takagiFactor_simple_iff_signs _ hp hi U V

private def weights : Fin 3 → ℝ := ![1, 1, 0]
-- On diag(1,1,0) independent blocks assemble at the original (not reordered) entries.
example (B : TakagiBlocks weights) : let D := diagonal fun i => (weights i : ℂ)
    B.matrix ∈ unitaryGroup (Fin 3) ℂ ∧ B.matrix * D * B.matrixᵀ = D ∧
    B.matrix 0 1 = ((B.positiveBlock 1 zero_lt_one ⟨0, rfl⟩ ⟨1, rfl⟩ : ℝ) : ℂ) ∧
    B.matrix 2 2 = B.zeroBlock ⟨2, rfl⟩ ⟨2, rfl⟩ ∧ B.matrix 0 2 = 0 := by
  intro D
  have h := B.unitary_and_fixes (by intro i; fin_cases i <;> norm_num [weights])
  exact ⟨h.1, h.2, by simp [TakagiBlocks.matrix, weights],
    by simp [TakagiBlocks.matrix, weights], by simp [TakagiBlocks.matrix, weights]⟩

private noncomputable def twist : M 3 := !![0, -1, 0; 1, 0, 0; 0, 0, Complex.I]

-- A quarter turn on the repeated positive block and a nonreal phase on the zero block.
private theorem twist_unitary : twist ∈ unitaryGroup (Fin 3) ℂ := by
  apply mem_unitaryGroup_iff.mpr; ext i j
  change ∑ k : Fin 3, twist i k * star (twist j k) = _
  fin_cases i <;> fin_cases j <;> norm_num [twist, Fin.sum_univ_three, Matrix.one_apply,
    Complex.star_def, Complex.I_mul_I]

example : let D := diagonal fun i => (weights i : ℂ)
    twist * D * twistᵀ = D ∧ (twist 2 2).im = 1 ∧
      ∃! B : TakagiBlocks weights, twist = B.matrix := by
  intro D
  have hd (i : Fin 3) : 0 ≤ weights i := by fin_cases i <;> norm_num [weights]
  have h := TakagiBlocks.fixes_diagonal_iff weights hd ⟨twist, twist_unitary⟩
  have he : twist * D * twistᵀ = D := by
    apply h.mpr; constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [weights, twist]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [weights, twist]
  refine ⟨he, by simp [twist], ?_⟩
  have hall := (takagiFactor_iff_unique_blocks weights hd 1 twist).mp
    ⟨twist_unitary, by simpa using he⟩
  simpa using hall

end Matrix.TakagiFreedomTests
