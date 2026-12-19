/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeRightHomologyFunctorComposition

/-!
# Coefficient rectangles for the native primed right-homology comparison

Right-only local preservation gives coefficient rectangles on the actual
original homology object. The native right-data map first gives its square
at the selected right-data object. Naturality on that data's original
homology Iso then gives the square for the native primed comparison.

The two-stage formulas expand the primed comparison supplied by the right-data
composition module. Coefficient transformations may be noninvertible, and only
the endpoints of the joint rectangle need the stated preservation and homology.
Every comparison is the existing native `mapHomologyIso'`; no additional
comparison Iso, left-preservation condition or global exactness is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.NativeRightHomologyCoefficientComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open NativeLocalHomologyPreservationComposition NativeRightHomologyComposition

attribute [local instance] preservesRightHomologyOf_comp

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (S : ShortComplex C) [S.HasHomology]

section OneStage

variable (F G : C ⥤ D)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [(S.map F).HasHomology] [(S.map G).HasHomology]
  [F.PreservesRightHomologyOf S] [G.PreservesRightHomologyOf S]

/-- An arbitrary coefficient transformation gives the original homology square
for the native primed comparison under right-only local preservation. The native
right-data square is transported by the inverse of its original homology Iso;
actual naturality supplies that transport, with no left-homology assumption. -/
@[reassoc]
theorem coefficient_rectangle (τ : F ⟶ G) :
    homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso' G).hom =
      (S.mapHomologyIso' F).hom ≫ τ.app S.homology := by
  let h := S.homologyData.right
  have hh := (RightHomologyMapData.natTransApp h τ).homologyMap_comm
  change homologyMap (S.mapNatTrans τ) ≫ (h.map G).homologyIso.hom =
    (h.map F).homologyIso.hom ≫ τ.app h.H at hh
  rw [RightHomologyData.mapHomologyIso'_eq h F,
    RightHomologyData.mapHomologyIso'_eq h G]
  change homologyMap (S.mapNatTrans τ) ≫ (h.map G).homologyIso.hom ≫
      G.map h.homologyIso.inv =
    (h.map F).homologyIso.hom ≫ F.map h.homologyIso.inv ≫ τ.app S.homology
  calc
    homologyMap (S.mapNatTrans τ) ≫ (h.map G).homologyIso.hom ≫
        G.map h.homologyIso.inv =
      (h.map F).homologyIso.hom ≫ τ.app h.H ≫ G.map h.homologyIso.inv := by
        rw [← assoc, hh, assoc]
    _ = (h.map F).homologyIso.hom ≫ F.map h.homologyIso.inv ≫
        τ.app S.homology :=
      congrArg (fun k => (h.map F).homologyIso.hom ≫ k)
        (τ.naturality h.homologyIso.inv).symm

/-- The inverse of the native primed comparison transports the same arbitrary
coefficient square back to mapped homology. Cancellation uses its earned Iso;
neither the coefficient transformation nor an independently supplied reader
needs to be invertible, and no left-preservation condition is added. -/
@[reassoc]
theorem coefficient_rectangle_inv (τ : F ⟶ G) :
    τ.app S.homology ≫ (S.mapHomologyIso' G).inv =
      (S.mapHomologyIso' F).inv ≫ homologyMap (S.mapNatTrans τ) := by
  apply (cancel_mono (S.mapHomologyIso' G).hom).1
  simp only [assoc, Iso.inv_hom_id, comp_id]
  rw [coefficient_rectangle S F G τ, Iso.inv_hom_id_assoc]

end OneStage

section FirstCoefficient

variable (F F' : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [(S.map F).HasHomology] [(S.map F').HasHomology]
  [((S.map F).map G).HasHomology] [((S.map F').map G).HasHomology]
  [F.PreservesRightHomologyOf S] [F'.PreservesRightHomologyOf S]
  [G.PreservesRightHomologyOf (S.map F)]
  [G.PreservesRightHomologyOf (S.map F')]

/-- Changing the first coefficient in an actual two-stage right-preserved model
gives the expanded native primed square, evaluated by `G.map (τ.app S.homology)`.
The original short complex and the two mapped endpoint homologies are explicit;
all local preservation conditions are right-only and `τ` may be noninvertible. -/
@[reassoc]
theorem first_coefficient (τ : F ⟶ F') :
    homologyMap (S.mapNatTrans (whiskerRight τ G)) ≫
      ((S.map F').mapHomologyIso' G).hom ≫ G.map (S.mapHomologyIso' F').hom =
    ((S.map F).mapHomologyIso' G).hom ≫ G.map (S.mapHomologyIso' F).hom ≫
      G.map (τ.app S.homology) := by
  have h := coefficient_rectangle S (F ⋙ G) (F' ⋙ G) (whiskerRight τ G)
  simpa only [mapHomologyIso'_comp_hom, assoc] using h

end FirstCoefficient

section SecondCoefficient

variable (F : C ⥤ D) (G G' : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms]
  [(S.map F).HasHomology]
  [((S.map F).map G).HasHomology] [((S.map F).map G').HasHomology]
  [F.PreservesRightHomologyOf S]
  [G.PreservesRightHomologyOf (S.map F)]
  [G'.PreservesRightHomologyOf (S.map F)]

/-- Changing the second coefficient evaluates the actual transformation at
`F.obj S.homology` in the two-stage primed square. The two right-preserved
second-stage images retain their actual homology choices; no first-stage image
projectivity, left preservation or global exactness is needed. -/
@[reassoc]
theorem second_coefficient (υ : G ⟶ G') :
    homologyMap (S.mapNatTrans (whiskerLeft F υ)) ≫
      ((S.map F).mapHomologyIso' G').hom ≫ G'.map (S.mapHomologyIso' F).hom =
    ((S.map F).mapHomologyIso' G).hom ≫ G.map (S.mapHomologyIso' F).hom ≫
      υ.app (F.obj S.homology) := by
  have h := coefficient_rectangle S (F ⋙ G) (F ⋙ G') (whiskerLeft F υ)
  simpa only [mapHomologyIso'_comp_hom, assoc] using h

end SecondCoefficient

section JointCoefficients

variable (F F' : C ⥤ D) (G G' : D ⥤ E)
  [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms]
  [(S.map F).HasHomology] [(S.map F').HasHomology]
  [((S.map F).map G).HasHomology] [((S.map F').map G').HasHomology]
  [F.PreservesRightHomologyOf S] [F'.PreservesRightHomologyOf S]
  [G.PreservesRightHomologyOf (S.map F)]
  [G'.PreservesRightHomologyOf (S.map F')]

/-- Joint first and second coefficient transport uses the original horizontal
transformation `whiskerRight τ G ≫ whiskerLeft F' υ`. Only the two composite
endpoints need right preservation and actual homology; the intermediate
coefficient image need not satisfy either condition. The original value moves
first by `G.map (τ.app S.homology)` and then by `υ.app (F'.obj S.homology)`. -/
@[reassoc]
theorem joint_coefficient (τ : F ⟶ F') (υ : G ⟶ G') :
    homologyMap (S.mapNatTrans (whiskerRight τ G ≫ whiskerLeft F' υ)) ≫
      ((S.map F').mapHomologyIso' G').hom ≫ G'.map (S.mapHomologyIso' F').hom =
    ((S.map F).mapHomologyIso' G).hom ≫ G.map (S.mapHomologyIso' F).hom ≫
      G.map (τ.app S.homology) ≫ υ.app (F'.obj S.homology) := by
  have h := coefficient_rectangle S (F ⋙ G) (F' ⋙ G')
    (whiskerRight τ G ≫ whiskerLeft F' υ)
  simpa only [mapHomologyIso'_comp_hom, assoc] using h

end JointCoefficients

end CategoryTheory.ShortComplex.NativeRightHomologyCoefficientComposition
