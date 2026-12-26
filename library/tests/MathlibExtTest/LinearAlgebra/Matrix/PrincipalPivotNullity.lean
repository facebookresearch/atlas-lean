/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PrincipalPivotNullity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Tests for the principal pivot transform and its nullity theorem -/

open Matrix
open scoped symmDiff

namespace PrincipalPivotBoundary

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

-- Pivoting every coordinate gives the ordinary inverse, not the inverse transpose.
private lemma full_pivot (A : Matrix ι ι K) :
    A.principalPivotTransform Finset.univ = A⁻¹ := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  ext i j
  simp only [principalPivotTransform, submatrix_apply,
    Equiv.sumCompl_symm_apply_of_pos (Finset.mem_univ i),
    Equiv.sumCompl_symm_apply_of_pos (Finset.mem_univ j), fromBlocks_apply₁₁]
  exact congrArg (fun M : Matrix (Finset.univ : Finset ι) (Finset.univ : Finset ι) K ↦
    M ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩) (A.inv_submatrix_equiv e e)

-- No invertibility of A is needed for the empty pivot.
example (A : Matrix ι ι K) : A.principalPivotTransform ∅ = A := by
  ext i j
  have hi : i ∉ (∅ : Finset ι) := Finset.notMem_empty _
  have hj : j ∉ (∅ : Finset ι) := Finset.notMem_empty _
  simp [principalPivotTransform, submatrix_apply, Equiv.sumCompl_symm_apply_of_neg hi,
    Equiv.sumCompl_symm_apply_of_neg hj, Matrix.mul_apply]

private lemma full_sets (X Y : Finset ι) :
    let R := Finset.univ \ (X ∆ Y)
    X ∆ R = Yᶜ ∧ Y ∆ R = Xᶜ := by
  dsimp only
  constructor <;> ext i <;> by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
    simp [Finset.mem_symmDiff, hx, hy]


-- For a full pivot the row and column complements switch places, even for rectangular blocks.
example (A : Matrix ι ι K) (hA : IsUnit A.det) (X Y : Finset ι) :
    Module.finrank K (LinearMap.ker
      (((A⁻¹).submatrix ((↑) : X → ι) ((↑) : Y → ι)).mulVecLin)) =
    Module.finrank K (LinearMap.ker
      ((A.submatrix ((↑) : (Yᶜ : Finset ι) → ι) ((↑) : (Xᶜ : Finset ι) → ι)).mulVecLin)) := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hZ : IsUnit (A.submatrix e e).det := by
    rwa [det_submatrix_equiv_self]
  have h := Matrix.finrank_ker_principalPivotTransform_submatrix A Finset.univ X Y hZ
  dsimp only at h
  obtain ⟨hX, hY⟩ := full_sets X Y
  rw [full_pivot, hX, hY] at h
  exact h

end PrincipalPivotBoundary

namespace PivotExamples

private abbrev A : Matrix (Fin 3) (Fin 3) ℚ := !![2, 0, 4; 6, 0, 0; 0, 0, 0]
private abbrev Z : Finset (Fin 3) := {0}
private abbrev B : Matrix (Fin 3) (Fin 3) ℚ := !![1 / 2, 0, -2; 3, 0, -12; 0, 0, 0]

/-- Certify the inverse of the singleton pivot block by multiplying it out. -/
private lemma pivotInverse : (A.submatrix (Subtype.val : Z → Fin 3) Subtype.val)⁻¹ =
    (fun _ _ ↦ 1 / 2 : Matrix Z Z ℚ) := by
  apply Matrix.inv_eq_left_inv
  decide +kernel

/-- The off-diagonal entries have opposite signs, and the Schur correction turns `0` into `-12`. -/
private lemma pivotEntries : A.principalPivotTransform Z = B := by
  unfold Matrix.principalPivotTransform
  dsimp only
  rw [pivotInverse]
  decide +kernel

private abbrev block (T : Matrix (Fin 3) (Fin 3) ℚ) (X Y : Finset (Fin 3)) :=
  T.submatrix (Subtype.val : X → Fin 3) (Subtype.val : Y → Fin 3)

private noncomputable abbrev nullity (T : Matrix (Fin 3) (Fin 3) ℚ) (X Y : Finset (Fin 3)) :=
  Module.finrank ℚ (LinearMap.ker (block T X Y).mulVecLin)

private lemma nullity_eq (T : Matrix (Fin 3) (Fin 3) ℚ) (X Y : Finset (Fin 3)) :
    nullity T X Y = Y.card - (block T X Y).rank := by
  have h := (block T X Y).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  rw [Matrix.finrank_range_mulVecLin] at h
  change (block T X Y).rank + nullity T X Y = Y.card at h
  omega

/-- The selected rows `S` have right inverse `Q`, and every row of `M` is a combination of
those rows: `M = (M Q) S`. Thus `rank M` is exactly the number of selected rows. -/
private lemma rank_of_rows {m n : Type*} [Fintype n] {r : ℕ} (M : Matrix m n ℚ)
    (s : Fin r → m) (Q : Matrix n (Fin r) ℚ)
    (hInd : M.submatrix s id * Q = 1) (hSpan : M * Q * M.submatrix s id = M) : M.rank = r := by
  apply le_antisymm
  · calc
      M.rank = (M * Q * M.submatrix s id).rank := congrArg Matrix.rank hSpan.symm
      _ ≤ (M * Q).rank := Matrix.rank_mul_le_left ..
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
      _ = r := Fintype.card_fin _
  · calc
      r = (1 : Matrix (Fin r) (Fin r) ℚ).rank := by simp
      _ = (M.submatrix s id * Q).rank := congrArg Matrix.rank hInd.symm
      _ ≤ (M.submatrix s id).rank := Matrix.rank_mul_le_left ..
      _ ≤ M.rank := Matrix.rank_submatrix_le ..

private lemma nullity_of_zero (T : Matrix (Fin 3) (Fin 3) ℚ) (X Y : Finset (Fin 3))
    (h : block T X Y = 0) : nullity T X Y = Y.card := by
  rw [nullity_eq, h, Matrix.rank_zero, Nat.sub_zero]

private abbrev disjointRows : Finset (Fin 3) := {0}
private abbrev disjointCols : Finset (Fin 3) := {1, 2}
private abbrev overlapRows : Finset (Fin 3) := {0, 1}
private abbrev allCols : Finset (Fin 3) := Finset.univ

/-- On columns `1,2`, row `0` is `[0,-2]` after pivoting and `[0,4]` before. -/
private lemma disjoint_nullities : nullity B disjointRows disjointCols = 1 ∧
    nullity A disjointRows disjointCols = 1 := by
  let s : Fin 1 → disjointRows := fun _ ↦ ⟨0, by decide⟩
  constructor
  · rw [nullity_eq, rank_of_rows _ s (fun j _ ↦ if j.val = 2 then -1 / 2 else 0)
      (by decide +kernel) (by decide +kernel)]
    decide
  · rw [nullity_eq, rank_of_rows _ s (fun j _ ↦ if j.val = 2 then 1 / 4 else 0)
      (by decide +kernel) (by decide +kernel)]
    decide

/-- The two pivoted rows are proportional. Before pivoting they are independent: columns
`0,2` have minor `!![2,4;6,0]`, whose inverse supplies the displayed right inverse. -/
private lemma overlap_nullities : nullity B overlapRows allCols = 2 ∧
    nullity A overlapRows allCols = 1 := by
  constructor
  · let s : Fin 1 → overlapRows := fun _ ↦ ⟨0, by decide⟩
    rw [nullity_eq, rank_of_rows _ s (fun j _ ↦ if j.val = 0 then 2 else 0)
      (by decide +kernel) (by decide +kernel)]
    decide
  · let s : Fin 2 → overlapRows := ![⟨0, by decide⟩, ⟨1, by decide⟩]
    let Q : Matrix allCols (Fin 2) ℚ := fun j ↦ (!![0, 1 / 6; 0, 0; 1 / 4, -1 / 12]) j.val
    rw [nullity_eq, rank_of_rows _ s Q (by decide +kernel) (by decide +kernel)]
    decide

/- Pivoting on this proper, nonempty singleton satisfies the usual determinant hypothesis. -/
example : Z.Nonempty ∧ Z ⊂ Finset.univ ∧
    IsUnit (A.submatrix (Subtype.val : Z → Fin 3) Subtype.val).det := by
  refine ⟨by decide, by decide, Matrix.isUnit_det_of_left_inverse (B := fun _ _ ↦ 1 / 2) ?_⟩
  decide +kernel

/- The disjoint test: the correct mask is empty. Using all of `Z` instead drops the only row
and admits all three input coordinates, giving `3` instead of `1`. -/
example :
    let X := disjointRows
    let Y := disjointCols
    let R := Z \ (X ∆ Y)
    nullity (A.principalPivotTransform Z) X Y = 1 ∧
    nullity A (X ∆ R) (Y ∆ R) = 1 ∧ nullity A (X ∆ Z) (Y ∆ Z) = 3 := by
  dsimp only
  rw [pivotEntries]
  refine ⟨disjoint_nullities.1, ?_, ?_⟩
  · have hR : Z \ (disjointRows ∆ disjointCols) = ∅ := by decide
    rw [hR]
    simpa [Finset.symmDiff_def] using disjoint_nullities.2
  · rw [nullity_of_zero _ _ _ (by decide +kernel)]
    decide

/- At the overlap coordinate `0`, the symmetric-difference mask retains the pivot but the
union mask drops it. Removing row and column `0` leaves a zero `1 × 2` block. -/
example :
    let X := overlapRows
    let Y := allCols
    let R := Z \ (X ∆ Y)
    let W := Z \ (X ∪ Y)
    nullity (A.principalPivotTransform Z) X Y = 2 ∧
    nullity A (X ∆ R) (Y ∆ R) = 2 ∧ nullity A (X ∆ W) (Y ∆ W) = 1 := by
  dsimp only
  rw [pivotEntries]
  refine ⟨overlap_nullities.1, ?_, ?_⟩
  · rw [nullity_of_zero _ _ _ (by decide +kernel)]
    decide
  · have hW : Z \ (overlapRows ∪ allCols) = ∅ := by decide
    rw [hW]
    simpa [Finset.symmDiff_def] using overlap_nullities.2

end PivotExamples
