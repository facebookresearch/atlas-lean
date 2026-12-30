/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ProductDistanceBlockGluing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A two-dimensional shared block

The two cross-wing entries are different. The cofactor sum stays nonzero when changing a
single entry makes the left piece singular. A direct inverse certificate checks the two zero
cross-wing entries and a corrected shared diagonal entry.
-/

open Matrix Finset
namespace Matrix.ProductDistanceGluing.Examples

private abbrev C := Fin 2
private abbrev W := Fin 1
private abbrev I₃ := C ⊕ W
private abbrev I₄ := C ⊕ (W ⊕ W)
private def P : Matrix C W ℚ := !![1; 2]
private def Q : Matrix C W ℚ := !![0; 3]
private def U : Matrix W C ℚ := !![2, 0]
private def V : Matrix W C ℚ := !![3, -1]
private def val (a : ℚ) : Matrix W W ℚ := fun _ _ ↦ a
private def left (a : ℚ) := fromBlocks (1 : Matrix C C ℚ) P U (val a)
private def right := fromBlocks (1 : Matrix C C ℚ) Q V (val 1)
private def K (a : ℚ) := fromBlocks (1 : Matrix C C ℚ) (fromCols P Q) (fromRows U V)
  (fromBlocks (val a) (U * Q) (V * P) (val 1))
private def e : I₃ ≃ Fin 3 := finSumFinEquiv
private def e₄ : I₄ ≃ Fin 4 := ((Equiv.refl C).sumCongr finSumFinEquiv).trans finSumFinEquiv
private def cofs {i : Type*} [Fintype i] [DecidableEq i] (X : Matrix i i ℚ) :=
  ∑ a, ∑ b, X.adjugate a b

private lemma left_table (a : ℚ) : left a =
    (!![1, 0, 1; 0, 1, 2; 2, 0, a] : Matrix (Fin 3) (Fin 3) ℚ).submatrix e e := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
private lemma right_table : right =
    (!![1, 0, 0; 0, 1, 3; 3, -1, 1] : Matrix (Fin 3) (Fin 3) ℚ).submatrix e e := by decide

private lemma left_stats (a : ℚ) : (left a).det = a - 2 ∧ cofs (left a) = 2 * a - 2 := by
  rw [left_table, det_submatrix_equiv_self, cofs, adjugate_submatrix_equiv_self, adjugate_fin_three]
  have h0 : e (.inl 0) = 0 := rfl
  have h1 : e (.inl 1) = 1 := rfl
  have h2 : e (.inr 0) = 2 := rfl
  simp [det_fin_three, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.submatrix, h0, h1, h2]
  ring

private lemma right_stats : right.det = 4 ∧ cofs right = 10 := by
  rw [right_table, det_submatrix_equiv_self, cofs, adjugate_submatrix_equiv_self,
    adjugate_fin_three]
  decide +kernel

private lemma joint_stats (a : ℚ) : (K a).det = (a - 2) * 4 ∧ cofs (K a) = 10 * a - 12 := by
  obtain ⟨hd, hc, _⟩ := gluing P Q U V (val a) (val 1)
  change (K a).det = (left a).det * right.det at hd
  change cofs (K a) = cofs (left a) * right.det + (left a).det * cofs right -
    (Fintype.card C : ℚ) * (left a).det * right.det at hc
  rw [(left_stats a).1, right_stats.1] at hd
  rw [(left_stats a).1, (left_stats a).2, right_stats.1, right_stats.2, Fintype.card_fin] at hc
  exact ⟨hd, hc.trans (by push_cast; ring)⟩

example : (K 5).det = 12 ∧ cofs (K 5) = 38 := by norm_num [(joint_stats 5).1, (joint_stats 5).2]
private lemma singular_stats : (K 2).det = 0 ∧ cofs (K 2) = 8 := by
  norm_num [(joint_stats 2).1, (joint_stats 2).2]

private def tableInv : Matrix I₄ I₄ ℚ := (1 / 12 : ℚ) •
  (!![20, 0, -4, 0; 43, 3, -8, -9; -8, 0, 4, 0; -9, 3, 0, 3] :
    Matrix (Fin 4) (Fin 4) ℚ).submatrix e₄ e₄
private lemma actual_inv : (K 5)⁻¹ = tableInv := by
  apply inv_eq_left_inv
  decide +kernel

example : (K 5) (.inr (.inl 0)) (.inr (.inr 0)) = 0 ∧
    (K 5) (.inr (.inr 0)) (.inr (.inl 0)) = 1 := by decide +kernel

-- The public inverse formula and the direct certificate agree even on the shared coordinates.
example : (K 5)⁻¹ (.inl 1) (.inl 0) = 43/12 ∧
    (K 5)⁻¹ (.inr (.inl 0)) (.inr (.inr 0)) = 0 ∧
    (K 5)⁻¹ (.inr (.inr 0)) (.inr (.inl 0)) = 0 := by
  rw [actual_inv]; decide +kernel

example : (K 5)⁻¹.toBlocks₂₂ = fromBlocks (left 5)⁻¹.toBlocks₂₂ 0 0 right⁻¹.toBlocks₂₂ := by
  have ha : IsUnit (left 5).det := by rw [(left_stats _).1]; norm_num
  have hb : IsUnit right.det := by rw [right_stats.1]; norm_num
  have h := (gluing P Q U V (val 5) (val 1)).2.2 ha hb
  exact congrArg toBlocks₂₂ h

-- Even two nonzero piece determinants can have zero product over this ring.
example :
    let X : Matrix W W (ZMod 6) := !![2]
    let Y : Matrix W W (ZMod 6) := !![3]
    let M := fromBlocks (1 : Matrix W W (ZMod 6)) 0 0 X
    let N := fromBlocks (1 : Matrix W W (ZMod 6)) 0 0 Y
    let Z := fromBlocks (1 : Matrix W W (ZMod 6))
      (fromCols (0 : Matrix W W (ZMod 6)) 0) (fromRows (0 : Matrix W W (ZMod 6)) 0)
      (fromBlocks X (0 * (0 : Matrix W W (ZMod 6))) (0 * (0 : Matrix W W (ZMod 6))) Y)
    M.det ≠ 0 ∧ N.det ≠ 0 ∧ Z.det = 0 := by
  intro X Y M N Z
  have h := (gluing (0 : Matrix W W (ZMod 6)) 0 0 0 X Y).1
  change Z.det = M.det * N.det at h
  have hm : M.det = 2 := by simp [M, X]
  have hn : N.det = 3 := by simp [N, Y]
  rw [h, hm, hn]
  decide

end Matrix.ProductDistanceGluing.Examples
