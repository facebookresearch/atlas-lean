/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Squares with an original chain homotopy

A filled square retains its two original chain maps and a homotopy from the
upper-right composite to the lower-left composite. The orientation of the
homotopy determines the positive off-diagonal component in the cofiber map.
The data and its extensionality theorem apply to every complex shape.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {A B A' B' : HomologicalComplex C c}
  {φ : A ⟶ B} {ψ : A' ⟶ B'}

/-- A square retains the original maps and the homotopy between its two composites. -/
structure HomotopySquare (φ : A ⟶ B) (ψ : A' ⟶ B') where
  /-- The map on the source complexes. -/
  left : A ⟶ A'
  /-- The map on the target complexes. -/
  right : B ⟶ B'
  /-- The chosen homotopy has the orientation used by the native mapping-cone map. -/
  homotopy : Homotopy (φ ≫ right) (left ≫ ψ)

namespace HomotopySquare

/-- The two maps and all original homotopy components determine the filled square. -/
@[ext]
theorem ext {s t : HomotopySquare φ ψ}
    (hl : s.left = t.left) (hr : s.right = t.right)
    (hh : ∀ i j, s.homotopy.hom i j = t.homotopy.hom i j) : s = t := by
  rcases s with ⟨a, b, h⟩
  rcases t with ⟨a', b', h'⟩
  dsimp at hl hr hh
  cases hl
  cases hr
  rcases h with ⟨f, hf, hcomm⟩
  rcases h' with ⟨f', hf', hcomm'⟩
  have hff : f = f' := by
    funext i j
    exact hh i j
  cases hff
  rfl

/-- An original commuting square has its native zero homotopy. -/
def ofComm (a : A ⟶ A') (b : B ⟶ B') (h : φ ≫ b = a ≫ ψ) :
    HomotopySquare φ ψ :=
  ⟨a, b, Homotopy.ofEq h⟩

/-- The source map of the commuting square is the originally supplied map. -/
@[simp]
lemma ofComm_left (a : A ⟶ A') (b : B ⟶ B') (h : φ ≫ b = a ≫ ψ) :
    (ofComm a b h).left = a := rfl

/-- The target map of the commuting square is the originally supplied map. -/
@[simp]
lemma ofComm_right (a : A ⟶ A') (b : B ⟶ B') (h : φ ≫ b = a ≫ ψ) :
    (ofComm a b h).right = b := rfl

/-- Every correction component of the native zero homotopy vanishes. -/
@[simp]
lemma ofComm_hom (a : A ⟶ A') (b : B ⟶ B') (h : φ ≫ b = a ≫ ψ) (i j : ι) :
    (ofComm a b h).homotopy.hom i j = 0 := rfl

/-- The original identity square has identity maps and its native zero homotopy. -/
def id (φ : A ⟶ B) : HomotopySquare φ φ :=
  ofComm (𝟙 A) (𝟙 B) (by rw [Category.comp_id, Category.id_comp])

/-- The source map of the identity square is the identity of the original source. -/
@[simp]
lemma id_left (φ : A ⟶ B) : (id φ).left = 𝟙 A := rfl

/-- The target map of the identity square is the identity of the original target. -/
@[simp]
lemma id_right (φ : A ⟶ B) : (id φ).right = 𝟙 B := rfl

/-- Every correction component of the identity square vanishes. -/
@[simp]
lemma id_hom (φ : A ⟶ B) (i j : ι) : (id φ).homotopy.hom i j = 0 := rfl

/-- The correction remains supported on the reverse edges of the original shape. -/
lemma hom_eq_zero_of_not_rel (s : HomotopySquare φ ψ) (i j : ι)
    (h : ¬ c.Rel j i) : s.homotopy.hom i j = 0 :=
  s.homotopy.zero i j h

end HomotopySquare
end HomologicalComplex.CofiberSquare
