/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import MathlibExt.Algebra.Homology.ShortComplex.NativeLocalHomologyPreservationComposition

/-!
# Coefficient rectangles under actual local homology preservation

The native short-complex coefficient map compares actual original homology
objects when its endpoint functors preserve their indicated local homology.
Expanding the earned two-stage comparisons gives the original first, second,
and joint coefficient rectangles without global finite-exactness assumptions.
The coefficient transformations are arbitrary and may be noninvertible.

Only the actual short complex and its native maps and homology choices occur.
The native `LeftHomologyMapData.natTransApp` supplies the coefficient square;
the public local-preservation composition theorems earn its endpoint classes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.NativeLocalHomologyCoefficientComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open NativeLocalHomologyPreservationComposition

attribute [local instance] preservesRightHomologyOf_comp

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (S : ShortComplex C) [S.HasHomology]

section FirstCoefficient

variable (F F' : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S]
  [F'.PreservesLeftHomologyOf S] [F'.PreservesRightHomologyOf S]
  [G.PreservesLeftHomologyOf (S.map F)] [G.PreservesRightHomologyOf (S.map F)]
  [G.PreservesLeftHomologyOf (S.map F')] [G.PreservesRightHomologyOf (S.map F')]

/-- The native first-coefficient rectangle under only actual local preservation
uses `G.map (τ.app S.homology)` at the original homology object. The two native
stage comparisons are expanded, while composite preservation and mapped homology
are earned from the stated local endpoint hypotheses. The map `τ` is arbitrary. -/
@[reassoc]
theorem first_coefficient (τ : F ⟶ F') :
    homologyMap (S.mapNatTrans (whiskerRight τ G)) ≫
      ((S.map F').mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F').hom =
    ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom ≫
      G.map (τ.app S.homology) := by
  have h := (LeftHomologyMapData.natTransApp S.homologyData.left
    (whiskerRight τ G)).homologyMap_comm
  change homologyMap (S.mapNatTrans (whiskerRight τ G)) ≫
      (S.mapHomologyIso (F' ⋙ G)).hom =
    (S.mapHomologyIso (F ⋙ G)).hom ≫ G.map (τ.app S.homology) at h
  simpa only [_root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom, assoc] using h

end FirstCoefficient

section SecondCoefficient

variable (F : C ⥤ D) (G G' : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms]
  [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S]
  [G.PreservesLeftHomologyOf (S.map F)] [G.PreservesRightHomologyOf (S.map F)]
  [G'.PreservesLeftHomologyOf (S.map F)] [G'.PreservesRightHomologyOf (S.map F)]

/-- The native second-coefficient rectangle evaluates the original arbitrary
transformation at `F.obj S.homology`. Actual local left/right preservation on
the indicated first-stage image suffices for both endpoint homology comparisons;
no global exactness or transformation-invertibility premise is required. -/
@[reassoc]
theorem second_coefficient (υ : G ⟶ G') :
    homologyMap (S.mapNatTrans (whiskerLeft F υ)) ≫
      ((S.map F).mapHomologyIso G').hom ≫ G'.map (S.mapHomologyIso F).hom =
    ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom ≫
      υ.app (F.obj S.homology) := by
  have h := (LeftHomologyMapData.natTransApp S.homologyData.left
    (whiskerLeft F υ)).homologyMap_comm
  change homologyMap (S.mapNatTrans (whiskerLeft F υ)) ≫
      (S.mapHomologyIso (F ⋙ G')).hom =
    (S.mapHomologyIso (F ⋙ G)).hom ≫ υ.app (F.obj S.homology) at h
  simpa only [_root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom, assoc] using h

end SecondCoefficient

section BothCoefficients

variable (F F' : C ⥤ D) (G G' : D ⥤ E)
  [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms]
  [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S]
  [F'.PreservesLeftHomologyOf S] [F'.PreservesRightHomologyOf S]
  [G.PreservesLeftHomologyOf (S.map F)] [G.PreservesRightHomologyOf (S.map F)]
  [G'.PreservesLeftHomologyOf (S.map F')] [G'.PreservesRightHomologyOf (S.map F')]

/-- Joint local coefficient transport uses the actual horizontal transformation
`whiskerRight τ G ≫ whiskerLeft F' υ`. Only its two composite endpoints need the
stated local homology preservation; the intermediate coefficient functor need
not preserve homology. The original homology value is first transported by
`G.map (τ.app S.homology)` and then by `υ.app (F'.obj S.homology)`. -/
@[reassoc]
theorem joint_coefficient (τ : F ⟶ F') (υ : G ⟶ G') :
    homologyMap (S.mapNatTrans (whiskerRight τ G ≫ whiskerLeft F' υ)) ≫
      ((S.map F').mapHomologyIso G').hom ≫ G'.map (S.mapHomologyIso F').hom =
    ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom ≫
      G.map (τ.app S.homology) ≫ υ.app (F'.obj S.homology) := by
  have h := (LeftHomologyMapData.natTransApp S.homologyData.left
    (whiskerRight τ G ≫ whiskerLeft F' υ)).homologyMap_comm
  change homologyMap (S.mapNatTrans (whiskerRight τ G ≫ whiskerLeft F' υ)) ≫
      (S.mapHomologyIso (F' ⋙ G')).hom =
    (S.mapHomologyIso (F ⋙ G)).hom ≫
      (G.map (τ.app S.homology) ≫ υ.app (F'.obj S.homology)) at h
  simpa only [_root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom, assoc] using h

/-- The two joint local coefficient orders agree on the original homology
object by actual naturality of `υ` on `τ.app S.homology`. Neither a desired
interchange square nor invertibility of either transformation is a premise. -/
@[reassoc]
theorem coefficient_order_interchange (τ : F ⟶ F') (υ : G ⟶ G') :
    G.map (τ.app S.homology) ≫ υ.app (F'.obj S.homology) =
      υ.app (F.obj S.homology) ≫ G'.map (τ.app S.homology) :=
  υ.naturality (τ.app S.homology)

end BothCoefficients

end CategoryTheory.ShortComplex.NativeLocalHomologyCoefficientComposition
