/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Regular
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.LinearAlgebra.Matrix.DiagonalCentralizer

/-!
# Eigenframes and conjugation

Any invertible matrix commuting with a regular matrix is diagonal in its
eigenframe. For any fixed ordering of its eigenvalues, two translates of a
frame that give this ordering differ by a matrix diagonal in the original
frame. The number of possible orderings is bounded by counting all maps on the
index set.

Over an algebraically closed field in positive dimension a determinant-one
connector can prescribe a frame up to scalar, hence prescribe its conjugation.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix
open scoped MatrixGroups

variable {I E : Type*} [Field E] [Fintype I] [DecidableEq I]
  {S T x y : GL I E} {v w : I → E}

/-- The diagonal entries after passing to the basis given by the columns of `S`. -/
def spectrumIn (S x : GL I E) : I → E := (S⁻¹ * x * S).val.diag

/-- The matrix is diagonal in the given basis. -/
def InTorus (S x : GL I E) : Prop := Framed S x (spectrumIn S x)

/-- Passing to the given basis converts the eigenvector equations into a
diagonal matrix identity. -/
theorem framed_iff : Framed S x v ↔ (S⁻¹ * x * S).val = diagonal v := by
  unfold Framed
  rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]
  constructor
  · intro e
    rw [e, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
  · intro e
    rw [← e, ← Matrix.mul_assoc, Units.mul_inv, one_mul]

/-- In an eigenframe the ordered eigenvalues are the diagonal entries. -/
theorem Framed.values (h : Framed S x v) : spectrumIn S x = v := by
  rw [spectrumIn, framed_iff.mp h, diag_diagonal]

/-- An invertible matrix diagonal in a frame has no zero eigenvalue
there, by `Matrix.isUnit_diagonal`. -/
theorem Framed.ne (h : Framed S x v) (i : I) : v i ≠ 0 := by
  have unit : IsUnit (diagonal v) := (framed_iff.mp h) ▸ (S⁻¹ * x * S).isUnit
  exact (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp unit) i).ne_zero

/-- Conjugation translates the eigenframe and preserves the ordering. -/
theorem Framed.conj (h : Framed S x v) (g : GL I E) : Framed (g * S) (g * x * g⁻¹) v := by
  rw [framed_iff, show (g * S)⁻¹ * (g * x * g⁻¹) * (g * S) = S⁻¹ * x * S by group]
  exact framed_iff.mp h

/-- Conjugation preserves regularity in the translated frame. -/
theorem Regular.conj (h : Regular S x) (g : GL I E) : Regular (g * S) (g * x * g⁻¹) := by
  obtain ⟨v, hv, inj⟩ := h
  exact ⟨v, hv.conj g, inj⟩

/-- Regularity in the given frame is equivalent to being diagonal there with
injective diagonal vector. -/
theorem regular_iff : Regular S x ↔ InTorus S x ∧ Function.Injective (spectrumIn S x) := by
  constructor
  · rintro ⟨v, h, inj⟩
    unfold InTorus
    rw [h.values]
    exact ⟨h, inj⟩
  · exact fun h => ⟨_, h⟩

/-- The identity belongs to every diagonal subgroup. -/
theorem inTorus_one (S : GL I E) : InTorus S 1 := by
  simp [InTorus, framed_iff, spectrumIn]

/-- By `Matrix.commute_diagonal_left_iff_of_injective`, anything commuting
with a regular matrix is diagonal in its eigenframe. -/
theorem Regular.centralizer (h : Regular S x) (e : x * y = y * x) : InTorus S y := by
  obtain ⟨v, hv, inj⟩ := h
  have comm : Commute (diagonal v) (S⁻¹ * y * S).val := by
    rw [← framed_iff.mp hv]
    change (S⁻¹ * x * S).val * _ = _ * (S⁻¹ * x * S).val
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    calc
      _ = S⁻¹ * (x * y) * S := by group
      _ = _ := by rw [e]; group
  exact framed_iff.mpr ((commute_diagonal_left_iff_of_injective v inj _).mp comm).diagonal_diag.symm

/-- For a regular element, two conjugators with equal outputs differ
by an element diagonal in the original frame. Apply `Regular.centralizer`,
which uses `Matrix.commute_diagonal_left_iff_of_injective`, to their ratio. -/
theorem Regular.same_image (h : Regular S x) {a b : GL I E}
    (eq : a * x * a⁻¹ = b * x * b⁻¹) : InTorus S (a⁻¹ * b) := by
  apply h.centralizer
  calc
    _ = a⁻¹ * (a * x * a⁻¹) * b := by group
    _ = _ := by rw [eq]; group

/-- Two translated frames for the same matrix with the same ordered
eigenvalues differ by an element of the original diagonal subgroup
if the entries are distinct. Reduce to `Regular.same_image` and hence to
`Matrix.commute_diagonal_left_iff_of_injective` in the original frame. -/
theorem Framed.same_order {a b : GL I E} (ha : Framed (a * S) x v)
    (hb : Framed (b * S) x v) (inj : Function.Injective v) : InTorus S (a⁻¹ * b) := by
  have regular : Regular S (a⁻¹ * x * a) := by
    refine ⟨v, ?_, inj⟩
    simpa using ha.conj a⁻¹
  apply regular.same_image (a := a) (b := b)
  have e : a⁻¹ * x * a = b⁻¹ * x * b := by
    have eq := Units.ext ((framed_iff.mp ha).trans (framed_iff.mp hb).symm)
    simpa [mul_assoc] using congrArg (fun z => S * z * S⁻¹) eq
  calc
    _ = x := by group
    _ = _ := by rw [e]; group

/-- Every entry of the ordered eigenvalue vector in a second eigenframe
is an entry of the first. Use `spectrum_diagonal`, `spectrum.units_conjugate'`
and `Set.range_subset_range_iff_exists_comp`. -/
theorem Framed.reindex (h : Framed S x v) (k : Framed T x w) :
    ∃ f : I → I, w = v ∘ f := by
  apply Set.range_subset_range_iff_exists_comp.mp
  rw [← spectrum_diagonal w, ← spectrum_diagonal v, ← framed_iff.mp k, ← framed_iff.mp h]
  simp only [Units.val_mul, spectrum.units_conjugate', Set.Subset.rfl]

/-- Over an algebraically closed field in positive dimension choose a
determinant-one connector between two invertible matrices such that the
resulting product acts by the prescribed conjugation on all matrices. -/
theorem align [IsAlgClosed E] [Nonempty I] (P S F : GL I E) :
    ∃ g : GL I E, g.val.det = 1 ∧
      ∀ Z : Matrix I I E, (P * g * S).val * Z * ((P * g * S)⁻¹).val =
        F.val * Z * (F⁻¹).val := by
  obtain ⟨a, g, _, det, eq⟩ := rescale (P⁻¹ * F * S⁻¹)
  have rel : (P * g * S).val = a • F.val := by
    rw [Units.val_mul, Units.val_mul, eq, Matrix.mul_smul, Matrix.smul_mul,
      ← Units.val_mul, ← Units.val_mul, show P * (P⁻¹ * F * S⁻¹) * S = F by group]
  refine ⟨g, det, fun Z => ?_⟩
  apply (P * g * S).isUnit.mul_right_cancel
  rw [Matrix.mul_assoc _ ((P * g * S)⁻¹).val, Units.inv_mul, mul_one, rel,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ (F⁻¹).val, Units.inv_mul, mul_one]

end MetaMathlibExt.SpecialLinearGrowth
