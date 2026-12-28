/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SimultaneousUnitaryBlockEncoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Scalar encodings and a similarity which cannot be unitary

A nonunitary diagonal change of basis rescales the two matrix units by reciprocal factors.
Their old adjoint relation is lost, so the two four-block encodings cannot be unitarily similar.
-/

namespace Matrix.TupleEncoding.Examples

private def scalarTuple (z : ℂ) : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ !![z]

example (z w : ℂ) : (∃ W : unitaryGroup (Fin 3 × Fin 1) ℂ,
    W.val * encode (scalarTuple z) = encode (scalarTuple w) * W.val) ↔ z = w := by
  rw [(unitary_iff_and_all_intertwiners (scalarTuple z) (scalarTuple w)).2.2.1]
  constructor
  · rintro ⟨U, e⟩
    have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ ↦ A 0 0) (e 0)
    have u := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ ↦ A 0 0) U.property.1
    change ((U.valᴴ * U.val) 0 0) = 1 at u
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero] at u
    have nz : U.val 0 0 ≠ 0 := by intro h; simp [h] at u
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero] at h
    change U.val 0 0 * z = w * U.val 0 0 at h
    exact mul_left_cancel₀ nz (h.trans (mul_comm _ _))
  · rintro rfl; exact ⟨1, fun i ↦ by simp⟩

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def A : Fin 2 → M := ![!![0, 1; 0, 0], !![0, 0; 1, 0]]
private noncomputable def B : Fin 2 → M := ![!![0, 2; 0, 0], !![0, 0; 1 / 2, 0]]
private def D : M := !![2, 0; 0, 1]

-- A genuine change of basis, already for a one-entry tuple.
example : ∃ W : unitaryGroup (Fin 3 × Fin 2) ℂ,
    W.val * encode (fun _ : Fin 1 ↦ A 0) = encode (fun _ : Fin 1 ↦ A 1) * W.val := by
  apply (unitary_iff_and_all_intertwiners _ _).2.2.1.mpr
  let S : M := !![0, 1; 1, 0]
  have u : S ∈ unitaryGroup (Fin 2) ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, conjTranspose_apply]
  refine ⟨⟨S, u⟩, fun _ ↦ ?_⟩
  change S * A 0 = A 1 * S
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ordinary : IsUnit D ∧ ∀ i, D * A i = B i * D := by
  constructor
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]; norm_num [D]
  · intro i; ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [D, A, B, Matrix.mul_apply, Fin.sum_univ_two]

private lemma incompatible : ¬∃ U : unitaryGroup (Fin 2) ℂ, ∀ i, U.val * A i = B i * U.val := by
  rintro ⟨U, h⟩
  have a : (A 0)ᴴ = A 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have b : (B 0)ᴴ ≠ B 1 := by
    intro e; have ee := congrArg (fun T : M ↦ T 1 0) e
    norm_num [conjTranspose_apply, B] at ee
  apply b
  have conj (i) : B i = U.val * A i * U.valᴴ := by
    rw [h, Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2, Matrix.mul_one]
  rw [conj 0, conj 1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, a,
    Matrix.mul_assoc]

private lemma separated : ¬∃ W : unitaryGroup (Fin 4 × Fin 2) ℂ,
    W.val * encode A = encode B * W.val :=
  fun h ↦ incompatible ((unitary_iff_and_all_intertwiners A B).2.2.1.mp h)

example : (∃ S : M, IsUnit S ∧ ∀ i, S * A i = B i * S) ∧
    ¬∃ W : unitaryGroup (Fin 4 × Fin 2) ℂ, W.val * encode A = encode B * W.val :=
  ⟨⟨D, ordinary⟩, separated⟩

end Matrix.TupleEncoding.Examples
