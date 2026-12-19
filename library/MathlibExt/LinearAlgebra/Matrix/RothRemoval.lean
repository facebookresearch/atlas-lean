/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Roth's removal theorem for the Sylvester equation

Similarity preserves the dimension of the space of matrices intertwining a fixed right-hand
operator with the target operator. Project such an intertwiner to its bottom block. Its kernel
is independent of the upper-right block, so comparison with the block diagonal case forces
surjectivity. Lifting the identity then solves the Sylvester equation.
-/

public section

open Module

namespace Matrix
namespace RothRemoval

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def homSpace {s : Type*} [Fintype s] (P : Matrix s s K) (B : Matrix n n K) :
    Submodule K (Matrix s n K) where
  carrier := {Y | P * Y = Y * B}
  zero_mem' := by simp
  add_mem' {Y Z} hY hZ := by
    change P * (Y + Z) = (Y + Z) * B
    rw [Matrix.mul_add, Matrix.add_mul, show P * Y = Y * B from hY, show P * Z = Z * B from hZ]
  smul_mem' t Y hY := by
    change P * (t • Y) = (t • Y) * B
    rw [Matrix.mul_smul, Matrix.smul_mul, show P * Y = Y * B from hY]

omit [DecidableEq n] in
private lemma hom_finrank_eq {s : Type*} [Fintype s] [DecidableEq s] {P D : Matrix s s K}
    (hc : IsConj P D) (B : Matrix n n K) :
    finrank K (homSpace P B) = finrank K (homSpace D B) := by
  obtain ⟨u, hu⟩ := hc
  have transport {L R : Matrix s s K} (U : Matrix s s K) (hU : U * L = R * U)
      (Y : homSpace L B) : U * (Y : Matrix s n K) ∈ homSpace R B := by
    change R * (U * Y.val) = (U * Y.val) * B
    rw [← Matrix.mul_assoc, ← hU, Matrix.mul_assoc,
      show L * Y.val = Y.val * B from Y.property, ← Matrix.mul_assoc]
  let e : homSpace P B ≃ₗ[K] homSpace D B :=
    { toFun := fun Y ↦ ⟨↑u * Y.val, transport _ hu Y⟩
      invFun := fun Y ↦ ⟨↑u⁻¹ * Y.val, transport _ hu.units_inv_symm_left Y⟩
      left_inv := fun Y ↦ by ext1; simp [← Matrix.mul_assoc]
      right_inv := fun Y ↦ by ext1; simp [← Matrix.mul_assoc]
      map_add' := fun Y Z ↦ by ext1; exact Matrix.mul_add ..
      map_smul' := fun t Y ↦ by ext1; exact Matrix.mul_smul .. }
  exact e.finrank_eq

variable (A : Matrix m m K) (B : Matrix n n K) (C : Matrix m n K)

private abbrev block := fromBlocks A C 0 B

omit [DecidableEq m] [DecidableEq n] in
private lemma parts (Y : Matrix (m ⊕ n) n K) : Y ∈ homSpace (block A B C) B ↔
    A * Y.toRows₁ + C * Y.toRows₂ = Y.toRows₁ * B ∧ B * Y.toRows₂ = Y.toRows₂ * B := by
  change block A B C * Y = Y * B ↔ _
  conv_lhs => rw [← fromRows_toRows Y]
  simp only [block, fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, zero_add,
    fromRows_ext_iff]

private def lower : homSpace (block A B C) B →ₗ[K] homSpace B B where
  toFun Y := ⟨Y.val.toRows₂, ((parts A B C _).mp Y.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- With the bottom block zero, the only remaining equation is AU=UB.
private def kerEquiv : LinearMap.ker (lower A B C) ≃ₗ[K] homSpace A B where
  toFun Y := ⟨Y.val.val.toRows₁, by
    have hz : Y.val.val.toRows₂ = 0 := congrArg Subtype.val Y.property
    change A * Y.val.val.toRows₁ = Y.val.val.toRows₁ * B
    simpa only [hz, Matrix.mul_zero, add_zero] using ((parts A B C _).mp Y.val.property).1⟩
  invFun U := ⟨⟨fromRows U.val 0, (parts A B C _).mpr
    (by simpa using (show A * U.val = U.val * B from U.property))⟩, rfl⟩
  left_inv Y := by
    apply Subtype.ext; apply Subtype.ext
    have hz : Y.val.val.toRows₂ = 0 := congrArg Subtype.val Y.property
    change fromRows Y.val.val.toRows₁ 0 = Y.val.val
    rw [← hz, fromRows_toRows]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma full_range (hc : IsConj (block A B C) (block A B 0)) :
    Function.Surjective (lower A B C) := by
  have onto : Function.Surjective (lower A B 0) := by
    intro Z; exact ⟨⟨fromRows 0 Z.val, (parts A B 0 _).mpr
      (by simpa using (show B * Z.val = Z.val * B from Z.property))⟩, rfl⟩
  have h₀ := (lower A B 0).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, (kerEquiv A B 0).finrank_eq] at h₀
  have h₁ := (lower A B C).finrank_range_add_finrank_ker
  rw [(kerEquiv A B C).finrank_eq, hom_finrank_eq hc] at h₁
  apply LinearMap.range_eq_top.mp; apply Submodule.eq_top_of_finrank_eq
  omega

end RothRemoval

/-- **Roth's removal theorem for a Sylvester equation.**
Let $A$ and $B$ be square matrices over a field, not necessarily of the same order, and let
$C$ have the row indices of $A$ and column indices of $B$. Then $AX-XB=C$ has a solution
over that field if and only if the block matrix with diagonal blocks $A,B$, upper-right
block $C$, and lower-left block zero is similar to the block diagonal matrix with blocks
$A,B$. The similarity is unrestricted; it need not be given as a shear. No assumption on
the spectra or characteristic is needed.

Source: A. Dmytryshyn, V. Futorny, T. Klymchuk and V. V. Sergeichuk, *Generalization of Roth's
solvability criteria to systems of matrix equations*, Linear Algebra and its Applications 527
(2017), 294–302, doi:10.1016/j.laa.2017.04.011, §1, opening paragraph, p. 2 of arXiv:1704.04670v1
(https://arxiv.org/pdf/1704.04670v1), which states the one-equation similarity criterion over
a field and attributes it to Roth. The empty block cases are included here. -/
theorem exists_mul_sub_mul_eq_iff_isConj_fromBlocks {K m n : Type*} [Field K] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m m K) (B : Matrix n n K)
    (C : Matrix m n K) : (∃ X : Matrix m n K, A * X - X * B = C) ↔
      IsConj (fromBlocks A C 0 B) (fromBlocks A 0 0 B) := by
  constructor
  · rintro ⟨X, rfl⟩
    let U (Z : Matrix m n K) := fromBlocks (1 : Matrix m m K) Z 0 (1 : Matrix n n K)
    have inv (Z : Matrix m n K) : U Z * U (-Z) = 1 := by
      simp [U, fromBlocks_multiply, fromBlocks_one]
    refine ⟨⟨U X, U (-X), inv X, by simpa using inv (-X)⟩, ?_⟩
    change U X * _ = _ * U X
    simp [U, fromBlocks_multiply, sub_add_cancel]
  · intro hc
    obtain ⟨Y, hY⟩ := RothRemoval.full_range A B C hc ⟨1, by change B * 1 = 1 * B; simp⟩
    have hy : Y.val.toRows₂ = 1 := congrArg Subtype.val hY
    have eq := ((RothRemoval.parts A B C _).mp Y.property).1
    rw [hy, Matrix.mul_one] at eq
    exact ⟨-Y.val.toRows₁, by rw [Matrix.mul_neg, Matrix.neg_mul, ← eq]; abel⟩

end Matrix
