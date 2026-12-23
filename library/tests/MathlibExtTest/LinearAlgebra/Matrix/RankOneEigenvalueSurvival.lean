/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankOneEigenvalueSurvival
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rank-one updates of a defective Jordan block

The rational Jordan block at `2` has a one-dimensional eigenspace but a double root of its
characteristic polynomial. Its left and right eigenvectors pair to zero. For this block,
`2` survives the update `J + x yᵀ` exactly when the left pairing or the right pairing vanishes.
-/

open Polynomial

namespace Matrix.JordanBlockTwo

/- The rational size-two Jordan block at `2`. -/
private def J : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 0, 2]

/- The standard right eigenvector. -/
private def e0 : Fin 2 → ℚ := ![1, 0]

/- The standard left eigenvector, written as a coordinate vector. -/
private def e1 : Fin 2 → ℚ := ![0, 1]

private lemma e0_ne_zero : e0 ≠ 0 := by decide

private lemma e1_ne_zero : e1 ≠ 0 := by decide

private lemma right_eigenvector : J *ᵥ e0 = (2 : ℚ) • e0 := by
  funext i
  fin_cases i <;> simp [J, e0, mulVec, dotProduct, Fin.sum_univ_two]

private lemma left_eigenvector : e1 ᵥ* J = (2 : ℚ) • e1 := by
  funext i
  fin_cases i <;> simp [J, e1, vecMul, dotProduct, Fin.sum_univ_two]

private lemma left_dot_right : dotProduct e1 e0 = 0 := by
  simp [dotProduct, Fin.sum_univ_two, e1, e0]

private lemma e0_dot_self : dotProduct e0 e0 = 1 := by simp [dotProduct, Fin.sum_univ_two, e0]

private lemma e1_dot_self : dotProduct e1 e1 = 1 := by simp [dotProduct, Fin.sum_univ_two, e1]

private lemma charpoly_J : J.charpoly = (X - C 2) ^ 2 := by
  simp [Matrix.charpoly, det_fin_two, J, pow_two]

private lemma rootMultiplicity_two : J.charpoly.rootMultiplicity 2 = 2 := by
  rw [charpoly_J, rootMultiplicity_X_sub_C_pow]

private lemma two_mem_spectrum_J : 2 ∈ spectrum ℚ J := by
  simp [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_J]

private lemma eigenspace_two : Module.End.eigenspace J.mulVecLin 2 = Submodule.span ℚ {e0} := by
  apply le_antisymm
  · intro w hw
    have h := congrFun (Module.End.mem_eigenspace_iff.mp hw) 0
    have hw₁ : w 1 = 0 := by
      simpa [J, mulVec, dotProduct, Fin.sum_univ_two] using h
    refine Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩
    funext i
    fin_cases i <;> simp [e0, hw₁]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Module.End.mem_eigenspace_iff.mpr right_eigenvector

private lemma finrank_eigenspace_two :
    Module.finrank ℚ (Module.End.eigenspace J.mulVecLin 2) = 1 := by
  rw [eigenspace_two, finrank_span_singleton e0_ne_zero]

/- At `2`, the characteristic polynomial of the update evaluates to minus the product of
its two pairings with the original eigenvectors. -/
private lemma eval_charpoly_update (x y : Fin 2 → ℚ) :
    (J + vecMulVec x y).charpoly.eval 2 = -(dotProduct e1 x * dotProduct y e0) := by
  simp [Matrix.eval_charpoly, det_fin_two, Matrix.scalar_apply, J, vecMulVec_apply, dotProduct,
    Fin.sum_univ_two, e0, e1]
  ring

private lemma two_mem_spectrum_update_iff (x y : Fin 2 → ℚ) :
    2 ∈ spectrum ℚ (J + vecMulVec x y) ↔ dotProduct e1 x = 0 ∨ dotProduct y e0 = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly_update]
  simp

/- Neither pairing vanishes; the update removes `2`. -/
private lemma removal : dotProduct e1 e1 = 1 ∧ dotProduct e0 e0 = 1 ∧
    J + vecMulVec e1 e0 = !![2, 1; 1, 2] ∧ 2 ∉ spectrum ℚ (J + vecMulVec e1 e0) := by
  refine ⟨e1_dot_self, e0_dot_self, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, e1, e0]
  · rw [two_mem_spectrum_update_iff, e1_dot_self, e0_dot_self]
    simp

/- Only the left pairing vanishes; `2` survives. -/
private lemma survival_left : dotProduct e1 e0 = 0 ∧ dotProduct e0 e0 = 1 ∧
    2 ∈ spectrum ℚ (J + vecMulVec e0 e0) :=
  ⟨left_dot_right, e0_dot_self, (two_mem_spectrum_update_iff _ _).2 (Or.inl left_dot_right)⟩

/- Only the right pairing vanishes; `2` survives. -/
private lemma survival_right : dotProduct e1 e1 = 1 ∧ dotProduct e1 e0 = 0 ∧
    2 ∈ spectrum ℚ (J + vecMulVec e1 e1) :=
  ⟨e1_dot_self, left_dot_right, (two_mem_spectrum_update_iff _ _).2 (Or.inr left_dot_right)⟩

-- The public result specializes to the independently calculated criterion, without a pairing
-- normalization (here the left and right eigenvectors pair to zero).
example (x y : Fin 2 → ℚ) :
    2 ∈ spectrum ℚ (J + vecMulVec x y) ↔ dotProduct y e0 = 0 ∨ dotProduct e1 x = 0 :=
  mem_spectrum_add_vecMulVec_iff J 2 e0 e1 x y finrank_eigenspace_two e0_ne_zero
    right_eigenvector e1_ne_zero left_eigenvector

end Matrix.JordanBlockTwo

namespace Matrix.RankOneExtensionExamples

open Complex

private def rotation : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

private def e₂ : Fin 2 → ℚ := ![0, 1]

private noncomputable def u : Fin 2 → ℂ := ![1, -I]

private noncomputable def v : Fin 2 → ℂ := ![1, I]

-- The eigenvalue does not come from the coefficient field.
example : I ∉ Set.range (algebraMap ℚ ℂ) := by
  rintro ⟨q, h⟩
  simpa using (congrArg im h : (q : ℂ).im = I.im)

-- Right and left eigenvectors use ordinary matrix multiplication, not a Hermitian pairing.
private lemma rightVec : rotation.map (algebraMap ℚ ℂ) *ᵥ u = I • u := by
  funext j
  fin_cases j <;> simp [rotation, u, mulVec, smul_eq_mul, vecHead, vecTail]

private lemma leftVec : v ᵥ* rotation.map (algebraMap ℚ ℂ) = I • v := by
  funext j
  fin_cases j <;> simp [rotation, v, vecMul, smul_eq_mul, vecHead, vecTail]

-- For x = y = e₂ the two update pairings have opposite signs, but neither vanishes.
example : (algebraMap ℚ ℂ ∘ e₂) ⬝ᵥ u = -I ∧ v ⬝ᵥ (algebraMap ℚ ℂ ∘ e₂) = I := by
  simp [e₂, u, v, vecHead, vecTail, Function.comp_def]

private theorem rotation_charpoly : rotation.charpoly = X ^ 2 + 1 := by
  simp [charpoly_fin_two, rotation, trace_fin_two, det_fin_two]

private theorem rotation_update_charpoly :
    (rotation + vecMulVec e₂ e₂).charpoly = X ^ 2 - X + 1 := by
  simp [charpoly_fin_two, trace_fin_two, det_fin_two, rotation, e₂, vecHead, vecTail]

-- The rational update changes the value of the characteristic polynomial at I from 0 to -I.
private theorem rotation_update_eval : aeval I (rotation + vecMulVec e₂ e₂).charpoly = -I := by
  simp [rotation_update_charpoly]
  ring

example : aeval I rotation.charpoly = 0 ∧ aeval I (rotation + vecMulVec e₂ e₂).charpoly ≠ 0 := by
  simp [rotation_charpoly, rotation_update_eval]

-- Over the extension the first component determines a vector in the eigenspace at i.
private lemma geom_one : Module.finrank ℂ
    (Module.End.eigenspace (rotation.map (algebraMap ℚ ℂ)).mulVecLin I) = 1 := by
  have h : Module.End.eigenspace (rotation.map (algebraMap ℚ ℂ)).mulVecLin I =
      Submodule.span ℂ {u} := by
    apply le_antisymm
    · intro w hw
      have he := congrFun (Module.End.mem_eigenspace_iff.mp hw) 0
      have he' : -w 1 = I * w 0 := by
        simpa [rotation, mulVec, dotProduct, Fin.sum_univ_two] using he
      refine Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩
      funext j
      fin_cases j <;> simp [u, he'.symm, mul_comm]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Module.End.mem_eigenspace_iff.mpr rightVec
  rw [h, finrank_span_singleton]
  intro he
  have h0 := congrFun he 0
  simp [u] at h0

example (x y : Fin 2 → ℚ) :
    aeval I (rotation + vecMulVec x y).charpoly = 0 ↔
      (algebraMap ℚ ℂ ∘ y) ⬝ᵥ u = 0 ∨ v ⬝ᵥ (algebraMap ℚ ℂ ∘ x) = 0 := by
  apply aeval_charpoly_add_vecMulVec_eq_zero_iff rotation I u v x y geom_one _ rightVec _ leftVec
  · intro h; have := congrFun h 0; simp [u] at this
  · intro h; have := congrFun h 0; simp [v] at this

end Matrix.RankOneExtensionExamples
