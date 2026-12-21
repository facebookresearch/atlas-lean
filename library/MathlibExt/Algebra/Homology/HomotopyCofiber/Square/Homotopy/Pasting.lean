/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Data

/-!
# Pasting original homotopy squares

Vertical pasting composes the two original maps. Its correction is the first
homotopy followed by the second target map plus the second homotopy preceded
by the first source map. Native equality homotopies retain the associations
of the original chain maps. These component formulas give strict identities
and associativity without imposing a neighbor condition on the shape.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : HomologicalComplex C c}
  {φ₀ : A₀ ⟶ B₀} {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂}
  {φ₃ : A₃ ⟶ B₃} {φ₄ : A₄ ⟶ B₄}

/-- Vertical pasting retains the original maps and their two transported homotopies. -/
def comp (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    HomotopySquare φ₀ φ₂ where
  left := s.left ≫ t.left
  right := s.right ≫ t.right
  homotopy :=
    ((Homotopy.ofEq (Category.assoc φ₀ s.right t.right).symm).trans
      (s.homotopy.compRight t.right)).trans
        ((Homotopy.ofEq (Category.assoc s.left φ₁ t.right)).trans
          ((t.homotopy.compLeft s.left).trans
            (Homotopy.ofEq (Category.assoc s.left t.left φ₂).symm)))

/-- The source map of the pasted square is the original composite. -/
@[simp]
lemma comp_left (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    (s.comp t).left = s.left ≫ t.left := rfl

/-- The target map of the pasted square is the original composite. -/
@[simp]
lemma comp_right (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) :
    (s.comp t).right = s.right ≫ t.right := rfl

/-- Pasting has the original two-term positive correction at every pair of degrees. -/
@[simp]
lemma comp_hom (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂) (i j : ι) :
    (s.comp t).homotopy.hom i j =
      s.homotopy.hom i j ≫ t.right.f j + s.left.f i ≫ t.homotopy.hom i j := by
  simp only [comp, Homotopy.trans, Homotopy.ofEq, Homotopy.compRight,
    Homotopy.compLeft, zero_add, add_zero]
  rfl

/-- Pasting with the original identity square on the source retains the whole filled square. -/
@[simp]
lemma id_comp (s : HomotopySquare φ₀ φ₁) : (id φ₀).comp s = s := by
  apply HomotopySquare.ext
  · simp only [comp_left, id_left, Category.id_comp]
  · simp only [comp_right, id_right, Category.id_comp]
  · intro i j
    simp only [comp_hom, id_hom, id_left, HomologicalComplex.id_f,
      Limits.zero_comp, Category.id_comp, zero_add]

/-- Pasting with the original identity square on the target retains the whole filled square. -/
@[simp]
lemma comp_id (s : HomotopySquare φ₀ φ₁) : s.comp (id φ₁) = s := by
  apply HomotopySquare.ext
  · simp only [comp_left, id_left, Category.comp_id]
  · simp only [comp_right, id_right, Category.comp_id]
  · intro i j
    simp only [comp_hom, id_hom, id_right, HomologicalComplex.id_f,
      Limits.comp_zero, Category.comp_id, add_zero]

/-- The original transported homotopies make vertical pasting strictly associative. -/
lemma comp_assoc (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂)
    (u : HomotopySquare φ₂ φ₃) : (s.comp t).comp u = s.comp (t.comp u) := by
  apply HomotopySquare.ext
  · simp only [comp_left, Category.assoc]
  · simp only [comp_right, Category.assoc]
  · intro i j
    simp only [comp_hom, comp_left, comp_right, HomologicalComplex.comp_f,
      Preadditive.add_comp, Preadditive.comp_add, Category.assoc, add_assoc]

/-- The three original corrections retain their ordered source and target maps. -/
lemma comp_three_hom (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂)
    (u : HomotopySquare φ₂ φ₃) (i j : ι) :
    ((s.comp t).comp u).homotopy.hom i j =
      s.homotopy.hom i j ≫ t.right.f j ≫ u.right.f j +
        s.left.f i ≫ t.homotopy.hom i j ≫ u.right.f j +
        s.left.f i ≫ t.left.f i ≫ u.homotopy.hom i j := by
  simp only [comp_hom, comp_left, HomologicalComplex.comp_f,
    Preadditive.add_comp, Category.assoc, add_assoc]

/-- Four pasted squares retain all four original correction contributions. -/
lemma comp_four_hom (s : HomotopySquare φ₀ φ₁) (t : HomotopySquare φ₁ φ₂)
    (u : HomotopySquare φ₂ φ₃) (v : HomotopySquare φ₃ φ₄) (i j : ι) :
    (((s.comp t).comp u).comp v).homotopy.hom i j =
      s.homotopy.hom i j ≫ t.right.f j ≫ u.right.f j ≫ v.right.f j +
        s.left.f i ≫ t.homotopy.hom i j ≫ u.right.f j ≫ v.right.f j +
        s.left.f i ≫ t.left.f i ≫ u.homotopy.hom i j ≫ v.right.f j +
        s.left.f i ≫ t.left.f i ≫ u.left.f i ≫ v.homotopy.hom i j := by
  simp only [comp_hom, comp_left, HomologicalComplex.comp_f,
    Preadditive.add_comp, Category.assoc, add_assoc]

/-- Pasting original commuting squares retains their original zero correction. -/
lemma ofComm_comp (a : A₀ ⟶ A₁) (b : B₀ ⟶ B₁) (h : φ₀ ≫ b = a ≫ φ₁)
    (a' : A₁ ⟶ A₂) (b' : B₁ ⟶ B₂) (h' : φ₁ ≫ b' = a' ≫ φ₂) :
    (ofComm a b h).comp (ofComm a' b' h') =
      ofComm (a ≫ a') (b ≫ b') (by
        rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]) := by
  apply HomotopySquare.ext
  · rfl
  · rfl
  · intro i j
    simp only [comp_hom, ofComm_hom, Limits.zero_comp, Limits.comp_zero, add_zero]

end HomologicalComplex.CofiberSquare.HomotopySquare
