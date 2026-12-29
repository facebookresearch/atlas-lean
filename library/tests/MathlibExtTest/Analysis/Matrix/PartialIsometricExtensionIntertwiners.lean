/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.PartialIsometricExtensionIntertwiners
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# How the freedom in an extension intertwiner depends on the defect

For the scaled two-dimensional shift, the defect is invertible and the diagonal blocks of
any intertwiner must coincide. For the identity input the defect vanishes, leaving the
second unitary block completely free.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix.PartialExtension.Examples

private abbrev Two := Fin 2
private abbrev M := Matrix Two Two ℂ
private abbrev Big := Matrix (Two ⊕ Two) (Two ⊕ Two) ℂ
private noncomputable def A : M := !![0, 1 / 2; 0, 0]
private noncomputable def B : M := !![0, 0; 1 / 2, 0]
private def S : M := !![0, 1; 1, 0]
private noncomputable def H : M := diagonal ![(Real.sqrt 3 / 2 : ℝ), (1 : ℂ)]

private lemma contract {T : M} (h : (1 - T * Tᴴ).PosSemidef) : ‖T‖ ≤ 1 := by
  have le : T * Tᴴ ≤ 1 := h
  have norm := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_self_mul_conjTranspose T).nonneg).mpr le
  change ‖T * star T‖ ≤ 1 at norm; rw [CStarRing.norm_self_mul_star] at norm
  nlinarith [norm_nonneg T]

private lemma defect_sq : 1 - A * Aᴴ = diagonal ![(3 / 4 : ℂ), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, conjTranspose_apply,
      Matrix.one_apply, diagonal_apply, map_ofNat]

private lemma contracts : ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 := by
  constructor
  · apply contract; rw [defect_sq]; apply PosSemidef.diagonal
    intro i; fin_cases i <;> norm_num [Complex.le_def]
  · apply contract
    have sq : 1 - B * Bᴴ = diagonal ![(1 : ℂ), 3 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, conjTranspose_apply,
          Matrix.one_apply, diagonal_apply, map_ofNat]
    rw [sq]; apply PosSemidef.diagonal; intro i; fin_cases i <;> norm_num [Complex.le_def]

private lemma defect_value : CFC.sqrt (1 - A * Aᴴ) = H := by
  apply CFC.sqrt_unique
  · rw [defect_sq, H, diagonal_mul_diagonal]; apply congrArg diagonal; funext i; fin_cases i
    · change ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = 3 / 4
      have ht : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [← Complex.ofReal_mul, ht]; norm_num
    · norm_num
  · apply nonneg_iff_posSemidef.mpr; apply PosSemidef.diagonal
    intro i; fin_cases i <;> norm_num [Complex.le_def]; positivity

private lemma full_defect : IsUnit H := by
  rw [isUnit_iff_isUnit_det, H, det_diagonal]; norm_num [Fin.prod_univ_two]

private lemma forced (W : Big) (hw : W ∈ unitaryGroup (Two ⊕ Two) ℂ)
    (e : W * block A = block B * W) :
    W.toBlocks₁₁ = W.toBlocks₂₂ := by
  obtain ⟨U, Z, _, fix, rfl⟩ :=
    ((similarity_iff_and_intertwiners A B contracts.1 contracts.2).2.2.2 W).mp ⟨hw, e⟩
  rw [defect_value] at fix
  have surj := (Matrix.mulVec_surjective_iff_isUnit (A := H)).mpr full_defect
  have z : Z.val = 1 := Matrix.ext_iff_mulVec.mpr fun x ↦ by
    obtain ⟨y, hy⟩ := surj x; simpa only [one_mulVec] using fix x ⟨y, hy⟩
  simp [z]

example : CFC.sqrt (1 - A * Aᴴ) = H ∧ IsUnit H ∧
    (fromBlocks S 0 0 S ∈ unitaryGroup (Two ⊕ Two) ℂ ∧
      fromBlocks S 0 0 S * block A = block B * fromBlocks S 0 0 S) ∧
    ∀ W : Big, W ∈ unitaryGroup (Two ⊕ Two) ℂ → W * block A = block B * W →
      W.toBlocks₁₁ = W.toBlocks₂₂ := by
  have u : S ∈ unitaryGroup Two ℂ := by
    apply mem_unitaryGroup_iff'.mpr; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply]
  have ab : S * A = B * S := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨defect_value, full_defect, ?_, forced⟩
  apply ((similarity_iff_and_intertwiners A B contracts.1 contracts.2).2.2.2 _).mpr
  exact ⟨⟨S, u⟩, 1, ab, fun x _ ↦ one_mulVec x, by simp⟩

private lemma wrong_second_block :
    ¬(fromBlocks S 0 0 (-S) ∈ unitaryGroup (Two ⊕ Two) ℂ ∧
      fromBlocks S 0 0 (-S) * block A = block B * fromBlocks S 0 0 (-S)) := by
  rintro ⟨hu, hw⟩
  have e : S = -S := forced _ hu hw
  have v := congrArg (fun T : M ↦ T 0 1) e; norm_num [S] at v

example (Z : unitaryGroup Two ℂ) :
    let W := fromBlocks (1 : M) 0 0 Z.val
    W ∈ unitaryGroup (Two ⊕ Two) ℂ ∧ W * block (1 : M) = block 1 * W := by
  have hc : ‖(1 : M)‖ ≤ 1 := by simp
  apply ((similarity_iff_and_intertwiners (1 : M) 1 hc hc).2.2.2 _).mpr
  refine ⟨1, Z, by simp, ?_, by simp⟩
  intro x hx; suffices x = 0 by simp [this]
  simpa using hx

end Matrix.PartialExtension.Examples
