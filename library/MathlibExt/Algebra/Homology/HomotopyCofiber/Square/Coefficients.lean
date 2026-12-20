/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Maps

/-!
# Preadditive coefficients of arbitrary-shape cofiber squares

The additive image of a square map agrees with the square map of its image,
through the native coefficient charts. Coordinate readers prove this
naturality without kernels, cokernels or global target biproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable (H : C ⥤ D) [H.Additive]
variable {K L K' L' K'' L'' : HomologicalComplex C c}
variable (φ : K ⟶ L) (ψ : K' ⟶ L') (χ : K'' ⟶ L'')
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] [HasHomotopyCofiber χ]

attribute [local instance] mappedCofiberData

local notation "FH" => H.mapHomologicalComplex c

/-- The actual mapped square acts between the native image cofibers. -/
def mappedSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mappedCofiber H φ ⟶ mappedCofiber H ψ :=
  mapSquare (FH.map φ) (FH.map ψ) (FH.mapArrow.map a)

/-- The mapped square retains the image of the original left coordinate. -/
@[reassoc] theorem mappedInlX_mappedSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hji : c.Rel j i) :
    mappedInlX H φ i j hji ≫ (mappedSquare H φ ψ a).f j =
      H.map (a.left.f i) ≫ mappedInlX H ψ i j hji :=
  inlX_mapSquare (FH.map φ) (FH.map ψ) (FH.mapArrow.map a) i j hji

/-- The mapped square retains the image of the original right coordinate. -/
@[reassoc] theorem mappedInrX_mappedSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ) (j : ι) :
    mappedInrX H φ j ≫ (mappedSquare H φ ψ a).f j =
      H.map (a.right.f j) ≫ mappedInrX H ψ j :=
  inrX_mapSquare (FH.map φ) (FH.map ψ) (FH.mapArrow.map a) j

/-- Identity squares remain identities under additive coefficients. -/
@[simp] theorem mappedSquare_id : mappedSquare H φ φ (𝟙 (Arrow.mk φ)) = 𝟙 _ := by
  unfold mappedSquare
  rw [Functor.map_id, mapSquare_id]

/-- Additive coefficients retain composition of the actual squares. -/
@[reassoc] theorem mappedSquare_comp (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (b : Arrow.mk ψ ⟶ Arrow.mk χ) :
    mappedSquare H φ χ (a ≫ b) = mappedSquare H φ ψ a ≫ mappedSquare H ψ χ b := by
  unfold mappedSquare
  rw [Functor.map_comp, mapSquare_comp]

/-- The native coefficient chart is natural in every original square. -/
@[reassoc] theorem coefficient_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    FH.map (mapSquare φ ψ a) ≫ (coefficientIso H ψ).hom =
      (coefficientIso H φ).hom ≫ mappedSquare H φ ψ a := by
  apply homotopyCofiber.mappedCofiber_hom_ext (H := H) (φ := φ)
  · intro i j hji
    change H.map (homotopyCofiber.inlX φ i j hji) ≫
        H.map ((mapSquare φ ψ a).f j) ≫ (coefficientIso H ψ).hom.f j =
      H.map (homotopyCofiber.inlX φ i j hji) ≫
        (coefficientIso H φ).hom.f j ≫ (mappedSquare H φ ψ a).f j
    calc
      _ = H.map (homotopyCofiber.inlX φ i j hji ≫ (mapSquare φ ψ a).f j) ≫
          (coefficientIso H ψ).hom.f j := by simp only [H.map_comp, Category.assoc]
      _ = H.map (a.left.f i) ≫ H.map (homotopyCofiber.inlX ψ i j hji) ≫
          (coefficientIso H ψ).hom.f j := by
        rw [inlX_mapSquare, H.map_comp]
        simp only [Category.assoc]
      _ = H.map (a.left.f i) ≫ mappedInlX H ψ i j hji := by
        rw [coefficientIso_inlX]
      _ = mappedInlX H φ i j hji ≫ (mappedSquare H φ ψ a).f j :=
        (mappedInlX_mappedSquare H φ ψ a i j hji).symm
      _ = (H.map (homotopyCofiber.inlX φ i j hji) ≫
          (coefficientIso H φ).hom.f j) ≫ (mappedSquare H φ ψ a).f j :=
        congrArg (fun z => z ≫ (mappedSquare H φ ψ a).f j)
          (coefficientIso_inlX φ H i j hji).symm
      _ = _ := Category.assoc _ _ _
  · intro j
    change H.map (homotopyCofiber.inrX φ j) ≫
        H.map ((mapSquare φ ψ a).f j) ≫ (coefficientIso H ψ).hom.f j =
      H.map (homotopyCofiber.inrX φ j) ≫
        (coefficientIso H φ).hom.f j ≫ (mappedSquare H φ ψ a).f j
    calc
      _ = H.map (homotopyCofiber.inrX φ j ≫ (mapSquare φ ψ a).f j) ≫
          (coefficientIso H ψ).hom.f j := by simp only [H.map_comp, Category.assoc]
      _ = H.map (a.right.f j) ≫ H.map (homotopyCofiber.inrX ψ j) ≫
          (coefficientIso H ψ).hom.f j := by
        rw [inrX_mapSquare, H.map_comp]
        simp only [Category.assoc]
      _ = H.map (a.right.f j) ≫ mappedInrX H ψ j := by rw [coefficientIso_inrX]
      _ = mappedInrX H φ j ≫ (mappedSquare H φ ψ a).f j :=
        (mappedInrX_mappedSquare H φ ψ a j).symm
      _ = (H.map (homotopyCofiber.inrX φ j) ≫
          (coefficientIso H φ).hom.f j) ≫ (mappedSquare H φ ψ a).f j :=
        congrArg (fun z => z ≫ (mappedSquare H φ ψ a).f j) (coefficientIso_inrX φ H j).symm
      _ = _ := Category.assoc _ _ _

/-- The inverse coefficient chart is natural in the same actual squares. -/
@[reassoc] theorem coefficient_inv_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mappedSquare H φ ψ a ≫ (coefficientIso H ψ).inv =
      (coefficientIso H φ).inv ≫ FH.map (mapSquare φ ψ a) := by
  apply (cancel_epi (coefficientIso H φ).hom).1
  rw [← Category.assoc, ← coefficient_naturality H φ ψ a, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- The square map after coefficients is the conjugate of the original map. -/
theorem mappedSquare_eq_conjugate (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mappedSquare H φ ψ a = (coefficientIso H φ).inv ≫
      FH.map (mapSquare φ ψ a) ≫ (coefficientIso H ψ).hom := by
  apply (cancel_epi (coefficientIso H φ).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (coefficient_naturality H φ ψ a).symm

/-- On shapes admitting the existing native arrow map, its coefficient law is preadditive. -/
@[reassoc] theorem mapArrowHom_coefficients (hc : ∀ j, ∃ i, c.Rel i j)
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    FH.map (homotopyCofiber.mapArrowHom φ ψ hc a) ≫ (coefficientIso H ψ).hom =
      (coefficientIso H φ).hom ≫
        homotopyCofiber.mapArrowHom (FH.map φ) (FH.map ψ) hc (FH.mapArrow.map a) := by
  rw [← mapSquare_eq_mapArrowHom φ ψ hc a,
    ← mapSquare_eq_mapArrowHom (FH.map φ) (FH.map ψ) hc (FH.mapArrow.map a)]
  exact coefficient_naturality H φ ψ a

/-- Addition of original squares is retained by the mapped square maps. -/
@[reassoc] theorem mappedSquare_add (a b : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mappedSquare H φ ψ (a + b) = mappedSquare H φ ψ a + mappedSquare H φ ψ b := by
  simp only [mappedSquare_eq_conjugate, mapSquare_add, Functor.map_add,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

/-- The zero original square remains zero after coefficients. -/
@[simp] theorem mappedSquare_zero :
    mappedSquare H φ ψ (0 : Arrow.mk φ ⟶ Arrow.mk ψ) = 0 := by
  simp only [mappedSquare_eq_conjugate, mapSquare_zero, Functor.map_zero,
    Limits.comp_zero, Limits.zero_comp]

end HomologicalComplex.CofiberSquare
