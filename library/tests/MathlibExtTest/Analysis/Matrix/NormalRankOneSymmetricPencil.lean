/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.NormalRankOneSymmetricPencil
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthogonal and oblique perturbations of a normal matrix

A complex rank-one projection need not already be transpose-symmetric in an eigenbasis
of the normal matrix. The negative test uses the matrix from Garcia–Wogen, Example 4,
p. 9. Its oblique-idempotent decomposition and the matrix certificate below are derived
here. The certificate implements the eigenvector orthogonality obstruction in the source.
-/

namespace Matrix.NormalProjectionPencil.Examples
open scoped ComplexConjugate
private abbrev F := Fin 3
private abbrev M := Matrix F F ℂ
private noncomputable def N : M := diagonal ![0, Complex.I, 2]
private noncomputable def P : M := !![1 / 2, -Complex.I / 2, 0; Complex.I / 2, 1 / 2, 0; 0, 0, 0]
private def T : M := !![0, 0, 1; 0, 1, 1; 0, 0, 0]
private def D : M := diagonal ![0, 1, 1]
private def J : M := !![0, 0, -1; 0, 0, -1; 0, 0, 1]
private def symmetrizable (A : M) := ∃ U : unitaryGroup F ℂ, ((U : M)ᴴ * A * (U : M)).IsSymm

private lemma rank_one {A : M} {u v : F → ℂ} (e : A = vecMulVec u v) (i : F) (hi : A i i ≠ 0) :
    A.rank = 1 := by
  apply le_antisymm (e ▸ rank_vecMulVec_le _ _)
  let f : Fin 1 → F := fun _ ↦ i
  have hn : (A.submatrix f f).det ≠ 0 := by rw [det_unique]; exact hi
  have h := A.rank_submatrix_le f f
  rw [rank_of_det_ne_zero hn, Fintype.card_fin] at h
  exact h
private lemma diag_normal (v : F → ℂ) : IsStarNormal (diagonal v) := by
  constructor; change (diagonal v)ᴴ * diagonal v = diagonal v * (diagonal v)ᴴ
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1
  funext i; exact mul_comm _ _
private lemma proj_facts : P.IsHermitian ∧ P * P = P ∧ P.rank = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, conjTranspose_apply]
  · ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      norm_num [P, Fin.sum_univ_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  · apply rank_one (u := ![1, Complex.I, 0]) (v := ![1 / 2, -Complex.I / 2, 0]) (i := 0)
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [P, vecMulVec, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
    · norm_num [P]
example : ¬P.IsSymm ∧ ∃ U : unitaryGroup F ℂ, ∀ a : ℂ,
    ((U : M)ᴴ * (N + a • P) * (U : M)).IsSymm := by
  refine ⟨?_, exists_unitary_forall_scalar N P (diag_normal _) proj_facts.1 proj_facts.2.1
    proj_facts.2.2⟩
  intro h; have e := congrArg Complex.im (h.apply 0 1); norm_num [P] at e

example : ¬Commute N P := by
  intro h
  have e := congrArg (fun A : M ↦ A 0 1) h.eq
  norm_num [N, P, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im] at e

-- A symmetric representative forces a unitary W with Tᵀ W = W T.
private lemma intertwiner {A : M} (h : symmetrizable A) :
    ∃ W : unitaryGroup F ℂ, Aᵀ * (W : M) = (W : M) * A := by
  obtain ⟨U, hs⟩ := h
  let B := (U : M)ᴴ * A * (U : M)
  have uu : (U : M) * (U : M)ᴴ = 1 := Unitary.coe_mul_star_self U
  have back : A = (U : M) * B * (U : M)ᴴ := by
    dsimp only [B]; calc A = ((U : M) * (U : M)ᴴ) * A * ((U : M) * (U : M)ᴴ) := by rw [uu]; simp
                         _ = _ := by simp only [Matrix.mul_assoc]
  let V := UnitaryGroup.map_star U
  have vu : (V : M)ᴴ * (V : M) = 1 := Unitary.coe_star_mul_self V
  have su : (U : M)ᴴ * (U : M) = 1 := Unitary.coe_star_mul_self U
  have tr : Aᵀ = (V : M) * B * (V : M)ᴴ := by
    conv_lhs => rw [back, transpose_mul, transpose_mul, hs.eq]
    have tv : (V : M)ᴴ = (U : M)ᵀ := by ext i j; simp [V, conjTranspose_apply]
    rw [tv, Matrix.mul_assoc (V : M) B]; rfl
  refine ⟨V * star U, ?_⟩
  change Aᵀ * ((V : M) * (U : M)ᴴ) = ((V : M) * (U : M)ᴴ) * A
  rw [tr]; conv_rhs => rw [back]
  calc (V : M) * B * (V : M)ᴴ * ((V : M) * (U : M)ᴴ) = (V : M) * B * (U : M)ᴴ := by
         rw [Matrix.mul_assoc ((V : M) * B), ← Matrix.mul_assoc (V : M)ᴴ, vu, Matrix.one_mul]
       _ = _ := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : M)ᴴ (U : M) _, su,
                     Matrix.one_mul]
private lemma impossible : ¬symmetrizable T := by
  intro h; obtain ⟨W, comm⟩ := intertwiner h
  have entry i j := congrArg (fun A : M ↦ A i j) comm
  -- The first two columns lie in the 0- and 1-eigenspaces of the transpose.
  have zero10 := entry 1 0
  have zero00 := entry 2 0
  have zero01 := entry 0 1
  have eq21 := entry 2 1
  simp [T, Matrix.mul_apply, Fin.sum_univ_succ] at zero10 zero00 zero01 eq21
  have e00 : W 0 0 = 0 := by simpa [zero10] using zero00
  have e21 : W 1 1 = W 2 1 := by simpa [← zero01] using eq21
  -- The first two columns must also be orthogonal unit vectors.
  have gram i j := congrArg (fun A : M ↦ A i j) (Unitary.coe_star_mul_self W)
  have g00 := gram 0 0
  have g01 := gram 0 1
  have g11 := gram 1 1
  simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply,
    e00, zero10, ← zero01] at g00 g01 g11
  have nz : W 2 0 ≠ 0 := by intro e; simp [e] at g00
  have z21 : W 2 1 = 0 := by simpa [nz] using g01
  simp [e21, z21] at g11
private lemma oblique : D - J = T ∧ J.rank = 1 ∧ J * J = J ∧ ¬J.IsHermitian := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, J, T, diagonal]
  · apply rank_one (u := ![-1, -1, 1]) (v := ![0, 0, 1]) (i := 2)
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, vecMulVec]
    · norm_num [J]
  · ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      norm_num [J, Fin.sum_univ_succ]
  · intro h; have e := h.apply 0 2; norm_num [J] at e
example : IsStarNormal D ∧ J.rank = 1 ∧ J * J = J ∧ ¬J.IsHermitian ∧ ¬symmetrizable (D - J) :=
  ⟨diag_normal _, oblique.2.1, oblique.2.2.1, oblique.2.2.2, oblique.1.symm ▸ impossible⟩

end Matrix.NormalProjectionPencil.Examples
