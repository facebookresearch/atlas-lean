/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ExtremeCorrelationGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for extremality of finite complex correlation matrices -/

open Matrix
open scoped ComplexOrder Matrix

namespace ComplexFrameExamples

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable abbrev Herm (r : ℕ) := selfAdjoint.submodule ℝ (Sq r)
private abbrev face {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ) (H : Sq r) := Vᴴ * H * V
private abbrev frameAtom {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ) (i : Fin n) : Sq r :=
  Matrix.vecMulVec (V.col i) (star (V.col i))

noncomputable section

/- The last two columns are `(3,4)/5` and `(3,4i)/5`. -/
private def fourColumns : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1, 0, ⟨3 / 5, 0⟩, ⟨3 / 5, 0⟩; 0, 1, ⟨4 / 5, 0⟩, ⟨0, 4 / 5⟩]

/- Delete the only column with a nonreal entry. -/
private def threeColumns : Matrix (Fin 2) (Fin 3) ℂ := fourColumns.submatrix id Fin.castSucc

private theorem span_columns_of_contains_axes {n : ℕ} (V : Matrix (Fin 2) (Fin n) ℂ)
    (i j : Fin n) (hi : V.col i = ![1, 0]) (hj : V.col j = ![0, 1]) :
    Submodule.span ℂ (Set.range V.col) = ⊤ := by
  let S := Submodule.span ℂ (Set.range V.col)
  have h (k : Fin n) : V.col k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  apply top_unique
  intro v _
  have he : v 0 • V.col i + v 1 • V.col j = v := by
    rw [hi, hj]
    funext k
    fin_cases k <;> simp [Pi.add_apply]
  exact he ▸ S.add_mem (S.smul_mem (v 0) (h i)) (S.smul_mem (v 1) (h j))

private theorem four_span_columns : Submodule.span ℂ (Set.range fourColumns.col) = ⊤ :=
  span_columns_of_contains_axes fourColumns 0 1 (by funext k; fin_cases k <;> rfl)
    (by funext k; fin_cases k <;> rfl)

private theorem three_span_columns : Submodule.span ℂ (Set.range threeColumns.col) = ⊤ :=
  span_columns_of_contains_axes threeColumns 0 1 (by funext k; fin_cases k <;> rfl)
    (by funext k; fin_cases k <;> rfl)

private theorem four_unit (k : Fin 4) : (fourColumnsᴴ * fourColumns) k k = 1 := by
  fin_cases k <;> apply Complex.ext <;>
    norm_num [fourColumns, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Complex.star_def, Complex.mul_re, Complex.mul_im]

private theorem three_unit (k : Fin 3) : (threeColumnsᴴ * threeColumns) k k = 1 :=
  four_unit k.castSucc

example : fourColumnsᴴ * fourColumns ∈ Matrix.complexCorrelationSet 4 :=
  ⟨Matrix.posSemidef_conjTranspose_mul_self _, four_unit⟩

example : threeColumnsᴴ * threeColumns ∈ Matrix.complexCorrelationSet 3 :=
  ⟨Matrix.posSemidef_conjTranspose_mul_self _, three_unit⟩

example : (fourColumnsᴴ * fourColumns).rank = 2 := by
  rw [Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols, four_span_columns]
  simp

example : (threeColumnsᴴ * threeColumns).rank = 2 := by
  rw [Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols, three_span_columns]
  simp

private theorem atoms_le_hermitian {n : ℕ} (V : Matrix (Fin 2) (Fin n) ℂ) :
    Submodule.span ℝ (Set.range (frameAtom V)) ≤ Herm 2 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change (frameAtom V k)ᴴ = frameAtom V k
  simp [frameAtom]

/- Reconstruct a Hermitian matrix with upper-right entry `x + yi`. The last two atoms
have upper-right entries `12/25` and `-12i/25`. Use them to match `x,y`, then use the
coordinate projectors to correct the two real diagonal entries. -/
private lemma four_atoms : Submodule.span ℝ (Set.range (frameAtom fourColumns)) = Herm 2 := by
  refine le_antisymm (atoms_le_hermitian _) ?_
  intro H hH
  change H.IsHermitian at hH
  have hd (k : Fin 2) : (H k k).im = 0 := by
    have h := congrArg Complex.im (hH.apply k k)
    change -(H k k).im = (H k k).im at h
    linarith
  have hr := congrArg Complex.re (hH.apply 0 1)
  have hi := congrArg Complex.im (hH.apply 0 1)
  change (H 1 0).re = (H 0 1).re at hr
  change -(H 1 0).im = (H 0 1).im at hi
  let c : ℝ := (25 / 12) * (H 0 1).re
  let d : ℝ := -(25 / 12) * (H 0 1).im
  let a : ℝ := (H 0 0).re - (9 / 25) * (c + d)
  let b : ℝ := (H 1 1).re - (16 / 25) * (c + d)
  let P := frameAtom fourColumns
  have he : a • P 0 + b • P 1 + c • P 2 + d • P 3 = H := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [P, frameAtom, fourColumns, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        Matrix.col_apply, Pi.star_apply, Complex.star_def, Complex.smul_re, Complex.smul_im,
        Complex.mul_re, Complex.mul_im, a, b, c, d, hd, hr] <;> linarith
  let S := Submodule.span ℝ (Set.range P)
  have h (k : Fin 4) (t : ℝ) : t • P k ∈ S := S.smul_mem t (Submodule.subset_span ⟨k, rfl⟩)
  exact he ▸ S.add_mem (S.add_mem (S.add_mem (h 0 a) (h 1 b)) (h 2 c)) (h 3 d)

/- The imaginary off-diagonal direction missing from the three real projectors. -/
private def imaginaryDirection : Sq 2 := !![0, -Complex.I; Complex.I, 0]

private theorem imaginaryDirection_mem : imaginaryDirection ∈ Herm 2 := by
  change imaginaryDirectionᴴ = imaginaryDirection
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [imaginaryDirection, conjTranspose_apply]

/- The imaginary part of the upper-right entry vanishes on the entire real span of the
first three atoms. It does not vanish on `imaginaryDirection`. -/
private lemma three_atoms : Submodule.span ℝ (Set.range (frameAtom threeColumns)) < Herm 2 := by
  refine lt_of_le_not_ge (atoms_le_hermitian _) fun h ↦ ?_
  have hzero (H : Sq 2) (hH : H ∈ Submodule.span ℝ (Set.range (frameAtom threeColumns))) :
      (H 0 1).im = 0 := by
    induction hH using Submodule.span_induction with
    | mem H hH =>
      obtain ⟨i, rfl⟩ := hH
      fin_cases i <;>
        norm_num [frameAtom, threeColumns, fourColumns, vecMulVec_apply, Matrix.col_apply,
          Complex.star_def, Complex.mul_im]
    | zero => rfl
    | add A B _ _ hA hB => simp [Matrix.add_apply, hA, hB]
    | smul a A _ hA => simp [Matrix.smul_apply, hA]
  have := hzero _ (h imaginaryDirection_mem)
  norm_num [imaginaryDirection] at this

/- All three real columns have zero quadratic measurement in this direction. -/
example (i : Fin 3) : face threeColumns imaginaryDirection i i = 0 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [face, threeColumns, fourColumns, imaginaryDirection, Matrix.mul_apply,
      Fin.sum_univ_two, conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.mul_im]

/- The genuinely complex column detects it. -/
example : face fourColumns imaginaryDirection 3 3 = ((24 / 25 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    norm_num [face, fourColumns, imaginaryDirection, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.mul_im]

/- A complex scalar multiple of the first atom is not even Hermitian. -/
example : Complex.I • frameAtom fourColumns 0 ∉ Herm 2 := by
  intro h
  change (Complex.I • frameAtom fourColumns 0).IsHermitian at h
  have he := congrArg Complex.im (h.apply 0 0)
  norm_num [frameAtom, fourColumns, Matrix.smul_apply, vecMulVec_apply, Matrix.col_apply,
    Complex.star_def] at he

-- Both Gram matrices have rank two; the nonreal fourth column changes extremality.
example : fourColumnsᴴ * fourColumns ∈ (Matrix.complexCorrelationSet 4).extremePoints ℝ :=
  (Matrix.gram_mem_extremePoints_complexCorrelationSet_iff fourColumns four_span_columns
    four_unit).mpr four_atoms

example : threeColumnsᴴ * threeColumns ∉ (Matrix.complexCorrelationSet 3).extremePoints ℝ := by
  intro h
  exact three_atoms.ne ((Matrix.gram_mem_extremePoints_complexCorrelationSet_iff
    threeColumns three_span_columns three_unit).mp h)

end

end ComplexFrameExamples

namespace CorrelationBoundary

-- The identity of order two is the midpoint of two different correlation matrices.
private def signs (s : ℂ) : Matrix (Fin 1) (Fin 2) ℂ := !![1, s]
private abbrev ends (s : ℂ) := (signs s)ᴴ * signs s

private lemma ends_mem (s : ℂ) (hs : s = 1 ∨ s = -1) : ends s ∈ Matrix.complexCorrelationSet 2 := by
  refine ⟨(signs s).posSemidef_conjTranspose_mul_self, ?_⟩
  intro i
  rcases hs with rfl | rfl <;> fin_cases i <;>
    norm_num [ends, signs, Matrix.mul_apply, Matrix.conjTranspose_apply]

example : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ (Matrix.complexCorrelationSet 2).extremePoints ℝ := by
  intro h
  have hav : (1 / 2 : ℝ) • ends 1 + (1 / 2 : ℝ) • ends (-1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ends, signs, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.real_smul, Matrix.one_apply]
  have he := h.2 (ends_mem 1 (Or.inl rfl)) (ends_mem (-1) (Or.inr rfl))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hav⟩
  have hv := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) he
  norm_num [ends, signs, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hv

end CorrelationBoundary
