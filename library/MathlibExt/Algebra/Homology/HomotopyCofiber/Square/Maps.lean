/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.ArrowComponents
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# Identity, composition and isomorphisms of cofiber squares

The source and target coordinate formulas make the all-shape square map
functorial. An isomorphism of arrows therefore has its native cofiber
isomorphism, with the same endpoint coordinate maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {K L K' L' K'' L'' : HomologicalComplex C c}
variable (φ : K ⟶ L) (ψ : K' ⟶ L') (χ : K'' ⟶ L'')
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] [HasHomotopyCofiber χ]

/-- The identity square gives the identity cofiber morphism. -/
@[simp] theorem mapSquare_id : mapSquare φ φ (𝟙 (Arrow.mk φ)) = 𝟙 _ := by
  apply hom_ext φ
  · intro i j hji
    rw [inlX_mapSquare]
    change (𝟙 (K.X i)) ≫ homotopyCofiber.inlX φ i j hji =
      homotopyCofiber.inlX φ i j hji ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · intro j
    rw [inrX_mapSquare]
    change (𝟙 (L.X j)) ≫ homotopyCofiber.inrX φ j =
      homotopyCofiber.inrX φ j ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- Composition of the original squares is retained on the cofibers. -/
@[reassoc] theorem mapSquare_comp (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (b : Arrow.mk ψ ⟶ Arrow.mk χ) :
    mapSquare φ χ (a ≫ b) = mapSquare φ ψ a ≫ mapSquare ψ χ b := by
  apply hom_ext φ
  · intro i j hji
    change homotopyCofiber.inlX φ i j hji ≫ (mapSquare φ χ (a ≫ b)).f j =
      homotopyCofiber.inlX φ i j hji ≫ (mapSquare φ ψ a).f j ≫
        (mapSquare ψ χ b).f j
    calc
      _ = (a.left.f i ≫ b.left.f i) ≫ homotopyCofiber.inlX χ i j hji := by
        rw [inlX_mapSquare]
        rfl
      _ = a.left.f i ≫ b.left.f i ≫ homotopyCofiber.inlX χ i j hji :=
        Category.assoc _ _ _
      _ = a.left.f i ≫ (homotopyCofiber.inlX ψ i j hji ≫ (mapSquare ψ χ b).f j) :=
        congrArg (fun z => a.left.f i ≫ z) (inlX_mapSquare ψ χ b i j hji).symm
      _ = (a.left.f i ≫ homotopyCofiber.inlX ψ i j hji) ≫
          (mapSquare ψ χ b).f j := (Category.assoc _ _ _).symm
      _ = (homotopyCofiber.inlX φ i j hji ≫ (mapSquare φ ψ a).f j) ≫
          (mapSquare ψ χ b).f j :=
        congrArg (fun z => z ≫ (mapSquare ψ χ b).f j) (inlX_mapSquare φ ψ a i j hji).symm
      _ = _ := Category.assoc _ _ _
  · intro j
    change homotopyCofiber.inrX φ j ≫ (mapSquare φ χ (a ≫ b)).f j =
      homotopyCofiber.inrX φ j ≫ (mapSquare φ ψ a).f j ≫ (mapSquare ψ χ b).f j
    calc
      _ = (a.right.f j ≫ b.right.f j) ≫ homotopyCofiber.inrX χ j := by
        rw [inrX_mapSquare]
        rfl
      _ = a.right.f j ≫ b.right.f j ≫ homotopyCofiber.inrX χ j := Category.assoc _ _ _
      _ = a.right.f j ≫ (homotopyCofiber.inrX ψ j ≫ (mapSquare ψ χ b).f j) :=
        congrArg (fun z => a.right.f j ≫ z) (inrX_mapSquare ψ χ b j).symm
      _ = (a.right.f j ≫ homotopyCofiber.inrX ψ j) ≫ (mapSquare ψ χ b).f j :=
        (Category.assoc _ _ _).symm
      _ = (homotopyCofiber.inrX φ j ≫ (mapSquare φ ψ a).f j) ≫
          (mapSquare ψ χ b).f j :=
        congrArg (fun z => z ≫ (mapSquare ψ χ b).f j) (inrX_mapSquare φ ψ a j).symm
      _ = _ := Category.assoc _ _ _

/-- An isomorphism of arrows gives its all-shape cofiber isomorphism. -/
@[simps!] def mapSquareIso (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    homotopyCofiber φ ≅ homotopyCofiber ψ where
  hom := mapSquare φ ψ a.hom
  inv := mapSquare ψ φ a.inv
  hom_inv_id := by rw [← mapSquare_comp, Iso.hom_inv_id, mapSquare_id]
  inv_hom_id := by rw [← mapSquare_comp, Iso.inv_hom_id, mapSquare_id]

/-- The isomorphism retains its actual target endpoint map. -/
@[reassoc] theorem inr_mapSquareIso_hom (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    homotopyCofiber.inr φ ≫ (mapSquareIso φ ψ a).hom =
      a.hom.right ≫ homotopyCofiber.inr ψ :=
  inr_mapSquare φ ψ a.hom

/-- The inverse isomorphism retains its inverse target endpoint map. -/
@[reassoc] theorem inr_mapSquareIso_inv (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    homotopyCofiber.inr ψ ≫ (mapSquareIso φ ψ a).inv =
      a.inv.right ≫ homotopyCofiber.inr φ :=
  inr_mapSquare ψ φ a.inv

/-- On shapes admitting the native construction, the arrow isomorphisms agree. -/
theorem mapSquareIso_eq_mapArrowIso (hc : ∀ j, ∃ i, c.Rel i j)
    (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    mapSquareIso φ ψ a = homotopyCofiber.mapArrowIso φ ψ hc a := by
  apply Iso.ext
  exact mapSquare_eq_mapArrowHom φ ψ hc a.hom

/-- The zero arrow square gives the zero cofiber morphism. -/
@[simp] theorem mapSquare_zero :
    mapSquare φ ψ (0 : Arrow.mk φ ⟶ Arrow.mk ψ) = 0 := by
  apply hom_ext φ
  · intro i j hji
    rw [inlX_mapSquare]
    change (0 : K.X i ⟶ K'.X i) ≫ homotopyCofiber.inlX ψ i j hji =
      homotopyCofiber.inlX φ i j hji ≫ (0 : (homotopyCofiber φ).X j ⟶ _)
    simp only [Limits.zero_comp, Limits.comp_zero]
  · intro j
    rw [inrX_mapSquare]
    change (0 : L.X j ⟶ L'.X j) ≫ homotopyCofiber.inrX ψ j =
      homotopyCofiber.inrX φ j ≫ (0 : (homotopyCofiber φ).X j ⟶ _)
    simp only [Limits.zero_comp, Limits.comp_zero]

/-- Addition of actual arrow squares is retained on the cofibers. -/
@[reassoc] theorem mapSquare_add (a b : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapSquare φ ψ (a + b) = mapSquare φ ψ a + mapSquare φ ψ b := by
  apply hom_ext φ
  · intro i j hji
    change homotopyCofiber.inlX φ i j hji ≫ (mapSquare φ ψ (a + b)).f j =
      homotopyCofiber.inlX φ i j hji ≫
        ((mapSquare φ ψ a).f j + (mapSquare φ ψ b).f j)
    simp only [Preadditive.comp_add, inlX_mapSquare]
    change (a.left.f i + b.left.f i) ≫ homotopyCofiber.inlX ψ i j hji =
      a.left.f i ≫ homotopyCofiber.inlX ψ i j hji +
        b.left.f i ≫ homotopyCofiber.inlX ψ i j hji
    exact Preadditive.add_comp _ _ _
  · intro j
    change homotopyCofiber.inrX φ j ≫ (mapSquare φ ψ (a + b)).f j =
      homotopyCofiber.inrX φ j ≫ ((mapSquare φ ψ a).f j + (mapSquare φ ψ b).f j)
    simp only [Preadditive.comp_add, inrX_mapSquare]
    change (a.right.f j + b.right.f j) ≫ homotopyCofiber.inrX ψ j =
      a.right.f j ≫ homotopyCofiber.inrX ψ j + b.right.f j ≫ homotopyCofiber.inrX ψ j
    exact Preadditive.add_comp _ _ _

/-- The all-shape square map is additive on each morphism group. -/
def mapSquareAddHom :
    (Arrow.mk φ ⟶ Arrow.mk ψ) →+ (homotopyCofiber φ ⟶ homotopyCofiber ψ) where
  toFun := mapSquare φ ψ
  map_zero' := mapSquare_zero φ ψ
  map_add' := mapSquare_add φ ψ

/-- Integer multiples of square maps retain their original coefficient. -/
@[reassoc] theorem mapSquare_zsmul (n : ℤ) (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapSquare φ ψ (n • a) = n • mapSquare φ ψ a :=
  by exact map_zsmul (mapSquareAddHom φ ψ) _ _

end HomologicalComplex.CofiberSquare
