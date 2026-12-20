/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Deformation

/-!
# The homotopy equivalence of the double cofiber

The double-cofiber projection and section are mutually inverse up to the
computed deformation. They give a homotopy equivalence, and therefore
isomorphisms in every homology degree. The projection itself need not
be an isomorphism of complexes: its contractible A coordinates can be
nonzero. Additive coefficients preserve this constructed equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The actual projection, section and deformation give the double-cofiber equivalence. -/
def doubleHomotopyEquiv :
    HomotopyEquiv (homotopyCofiber (first α β)) (homotopyCofiber β) where
  hom := projection α β
  inv := sectionMap α β
  homotopyHomInvId := projectionSectionHomotopy α β
  homotopyInvHomId := Homotopy.ofEq (sectionMap_projection α β)

/-- The equivalence's forward map is the computed projection. -/
@[simp] theorem doubleHomotopyEquiv_hom :
    (doubleHomotopyEquiv α β).hom = projection α β := rfl

/-- Its backward map is the computed section. -/
@[simp] theorem doubleHomotopyEquiv_inv :
    (doubleHomotopyEquiv α β).inv = sectionMap α β := rfl

/-- The projection induces its isomorphism in each homology degree. -/
def projectionHomologyIso (i : ℤ)
    [(homotopyCofiber (first α β)).HasHomology i] [(homotopyCofiber β).HasHomology i] :
    (homotopyCofiber (first α β)).homology i ≅ (homotopyCofiber β).homology i :=
  (doubleHomotopyEquiv α β).toHomologyIso i

/-- The forward homology chart is the map of the actual projection. -/
@[simp] theorem projectionHomologyIso_hom (i : ℤ)
    [(homotopyCofiber (first α β)).HasHomology i] [(homotopyCofiber β).HasHomology i] :
    (projectionHomologyIso α β i).hom = homologyMap (projection α β) i := rfl

/-- The backward homology chart is the map of the actual section. -/
@[simp] theorem projectionHomologyIso_inv (i : ℤ)
    [(homotopyCofiber (first α β)).HasHomology i] [(homotopyCofiber β).HasHomology i] :
    (projectionHomologyIso α β i).inv = homologyMap (sectionMap α β) i := rfl

/-- The projection is invertible in every homology degree. -/
instance homologyMap_projection_isIso (i : ℤ)
    [(homotopyCofiber (first α β)).HasHomology i] [(homotopyCofiber β).HasHomology i] :
    IsIso (homologyMap (projection α β) i) :=
  (projectionHomologyIso α β i).isIso_hom

/-- The two successive cofiber maps compose to zero after taking homology. -/
theorem first_second_homology_zero (i : ℤ)
    [(homotopyCofiber α).HasHomology i] [(homotopyCofiber (α ≫ β)).HasHomology i]
    [(homotopyCofiber β).HasHomology i] :
    homologyMap (first α β) i ≫ homologyMap (second α β) i = 0 := by
  rw [← homologyMap_comp, (firstSecondNullHomotopy α β).homologyMap_eq i,
    homologyMap_zero]

variable {D : Type uD} [Category.{vD} D] [Preadditive D] (H : C ⥤ D) [H.Additive]

/-- Additive coefficients preserve the computed double-cofiber homology chart. -/
def mappedProjectionHomologyIso (i : ℤ)
    [((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber (first α β))).HasHomology i]
    [((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber β)).HasHomology i] :
    ((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber (first α β))).homology i ≅
      ((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber β)).homology i :=
  (H.mapHomotopyEquiv (doubleHomotopyEquiv α β)).toHomologyIso i

/-- The mapped projection chart still uses the actual coefficient image of the projection. -/
@[simp] theorem mappedProjectionHomologyIso_hom (i : ℤ)
    [((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber (first α β))).HasHomology i]
    [((H.mapHomologicalComplex (.down ℤ)).obj (homotopyCofiber β)).HasHomology i] :
    (mappedProjectionHomologyIso α β H i).hom =
      homologyMap ((H.mapHomologicalComplex (.down ℤ)).map (projection α β)) i := rfl

end HomologicalComplex.CofiberComposition
