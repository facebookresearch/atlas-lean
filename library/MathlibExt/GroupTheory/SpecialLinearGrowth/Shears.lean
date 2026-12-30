/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Frames

/-!
# Independent variations by row and column shears

Testing a matrix on the diagonal and in each row shear frame detects all
entries. For the sum in `block_test`, require each vector to vanish at a fixed
pivot. Assume either that the extra block vanishes or that one other entry
vanishes in every row block. Then the off-diagonal entries detect the row and
column variations. The scalar direction is kept separate even when the
characteristic divides the dimension.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups

variable {I E : Type*} [Fintype I] [DecidableEq I] [Field E]

/-- The off-diagonal entries of row `i` are one and all other entries vanish. -/
def offRow (i : I) : Matrix I I E :=
  Matrix.of fun a b => if a = i ∧ b ≠ i then 1 else 0

private theorem square (i : I) : (offRow i : Matrix I I E) * offRow i = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  exact sum_eq_zero fun j _ => by by_cases eq : j = i <;> simp [offRow, eq]

/-- Add every other row to row `i` by left multiplication. -/
def shear (i : I) : GL I E where
  val := 1 + (offRow i : Matrix I I E)
  inv := 1 - (offRow i : Matrix I I E)
  val_inv := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, square, sub_zero, sub_add_cancel]
  inv_val := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, square,
      add_zero, add_sub_cancel_right]

private theorem see (i j : I) (hne : j ≠ i) (H : Matrix I I E) :
    (((shear i)⁻¹).val * H * (shear i).val : Matrix I I E) j j = H j j + H j i := by
  change ((1 - offRow i : Matrix I I E) * H * (1 + offRow i) : Matrix I I E) j j = _
  rw [mul_add, mul_one, sub_mul, one_mul, sub_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sub_apply]
  have eq (M : Matrix I I E) (k : I) : ((offRow i : Matrix I I E) * M) j k = 0 := by
    simp [Matrix.mul_apply, offRow, hne]
  have right (M : Matrix I I E) : (M * (offRow i : Matrix I I E)) j j = M j i := by
    simp [Matrix.mul_apply, offRow, hne]
  rw [eq, sub_zero, right, right, eq, sub_zero]

/-- A matrix over a field whose diagonal vanishes in the original
frame and each row shear frame must be zero. -/
theorem shear_test (H : Matrix I I E) (h : ∀ i, H i i = 0)
    (hc : ∀ i j, (((shear i)⁻¹).val * H * (shear i).val : Matrix I I E) j j = 0) :
    H = 0 := by
  ext a b
  by_cases hab : a = b
  · simpa [hab] using h b
  · have e := hc b a
    rw [see b a hab H, h, zero_add] at e
    exact e

private def shift (i : I) (v : I → E) :=
  (1 + offRow i) * diagonal v * (1 - offRow i)

private theorem off (i : I) (v : I → E) (a b : I) (hne : a ≠ b) :
    shift i v a b = if i = a then v b - v a else 0 := by
  have nil : offRow i * diagonal v * offRow i = 0 := by
    ext j k
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun l _ => by by_cases e : l = i <;> simp [mul_diagonal, offRow, e]
  unfold shift
  rw [add_mul, one_mul, mul_sub, mul_one, add_mul, nil, add_zero,
    Matrix.sub_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ hne]
  by_cases ha : i = a
  · subst i
    simp [offRow, hne.symm]
  · simp [offRow, ha, Ne.symm ha]

/-- Frames for the family of diagonal blocks in `block_test`. The outer `none`
indexes a column shear, `some none` the unchanged diagonal, and `some (some i)`
the row shear at `i`. -/
def blockFrame (c : I) : Option (Option I) → GL I E
  | none => ⟨((shear (E := E) c)⁻¹).valᵀ, (shear (E := E) c).valᵀ,
      by rw [← transpose_mul, Units.mul_inv, transpose_one],
      by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  | some none => 1
  | some (some i) => shear i

omit [Fintype I] in
private theorem vanish (p c : I) (pc : p ≠ c) (a : I → I → E) (w : I → E)
    (pivot : ∀ i, a i p = 0) (wp : w p = 0)
    (reserve : w = 0 ∨ ∀ i, a i c = 0)
    (h : ∀ i j, i ≠ j → a i j - a i i + (if c = j then w i - w j else 0) = 0) :
    a = 0 ∧ w = 0 := by
  have hi (i) : a i i = 0 := by
    by_cases e : i = p
    · subst i; exact pivot p
    simpa [pc.symm, pivot] using h i p e
  have hw : w = 0 := by
    rcases reserve with e | r
    · exact e
    have const (i) : w i = w c := by
      by_cases eq : i = c
      · rw [eq]
      simpa [r, hi, sub_eq_zero] using h i c eq
    exact funext fun i => (const i).trans ((const p).symm.trans wp)
  refine ⟨?_, hw⟩
  subst w
  ext i j
  by_cases ne : i = j
  · subst j; exact hi i
  simpa [hi] using h i j ne

/-- With distinct indices `p,c`, let all diagonal variation vectors
vanish at `p`. Assume either that the column block vanishes or that the
row blocks all vanish at `c`. Then the scalar and all vectors are zero
if the sum of the scalar matrix and the indicated conjugates vanishes. -/
theorem block_test (p c : I) (pc : p ≠ c) (u : Option (Option I) → I → E) (z : E)
    (pivot : ∀ j, u j p = 0)
    (reserve : u none = 0 ∨ ∀ i, u (some (some i)) c = 0)
    (h : z • (1 : Matrix I I E) + (∑ j, (blockFrame c j).val * diagonal (u j) *
      ((blockFrame c j)⁻¹).val) = 0) : z = 0 ∧ u = 0 := by
  have eq : z • (1 : Matrix I I E) + ((shift c (u none))ᵀ +
      (diagonal (u (some none)) + ∑ i, shift i (u (some (some i))))) = 0 := by
    rw [Fintype.sum_option, Fintype.sum_option] at h
    have col : (blockFrame c none).val * diagonal (u none) *
        ((blockFrame c none)⁻¹).val = (shift c (u none))ᵀ := by
      rw [shift, transpose_mul, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc]
      rfl
    rw [col, show blockFrame c (some none) = (1 : GL I E) from rfl,
      inv_one, Units.val_one, one_mul, mul_one] at h
    exact h
  obtain ⟨rows, last⟩ := vanish p c pc (fun i => u (some (some i))) (u none)
    (fun _ => pivot _) (pivot _) reserve (by
      intro i j ne
      have e := congrArg (fun M : Matrix I I E => M i j) eq
      simpa [Matrix.add_apply, Matrix.sum_apply, ne, off _ _ i j ne, off _ _ j i ne.symm,
        add_comm] using e)
  have all (i) : u (some (some i)) = 0 := congrFun rows i
  have rest (i : I) : z + u (some none) i = 0 := by
    have t := congrArg (fun M : Matrix I I E => M i i) eq
    simpa [all, last, shift] using t
  have hz : z = 0 := by simpa [pivot] using rest p
  refine ⟨hz, funext ?_⟩
  rintro (_ | _ | i)
  · exact last
  · exact funext fun j => by simpa [hz] using rest j
  · exact all i

end MetaMathlibExt.SpecialLinearGrowth
