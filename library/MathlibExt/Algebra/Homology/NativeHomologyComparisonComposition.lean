/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Iterated exact coefficients on actual complex homology

The native short-complex comparison for successive exact additive coefficients
gives comparisons in every degree of an arbitrary complex shape. This file
records its composition, source naturality, and the two-stage coefficient
rectangles. The coefficient transformations may be noninvertible: only the
functors, rather than their transformations, preserve finite limits and colimits.

All homology objects and comparison isomorphisms are native. No new homology
functor, equivalence, or selected model is constructed. The source law uses
`ShortComplex.mapHomologyIso_hom_naturality`; the coefficient laws use
`LeftHomologyMapData.natTransApp` and its native homology-map characteristic.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE uB vB uI

namespace HomologicalComplex.NativeHomologyComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} (c : ComplexShape ι)
  (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- In any degree `i` and any complex shape, the native comparison for `F ⋙ G`
is the comparison for `G` on the actual mapped complex, followed by `G.map` of
the comparison for `F`. The source is the original native homology object of
`K.sc i`, without a replacement complex or an assumed comparison. -/
@[reassoc]
theorem comparison_comp_hom (K : HomologicalComplex C c) (i : ι) :
    ((K.sc i).mapHomologyIso (F ⋙ G)).hom =
      ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).hom ≫
        G.map ((K.sc i).mapHomologyIso F).hom := by
  simpa only [] using
    (ShortComplex.mapHomologyIso_comp_hom (K.sc i) F G)

/-- The inverse comparison for two exact additive coefficients applies the
image of the first inverse and then the inverse for the second coefficient.
The degree, complex shape, and object and morphism universes are arbitrary. -/
@[reassoc]
theorem comparison_comp_inv (K : HomologicalComplex C c) (i : ι) :
    ((K.sc i).mapHomologyIso (F ⋙ G)).inv =
      G.map ((K.sc i).mapHomologyIso F).inv ≫
        ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).inv := by
  simpa only [] using
    (ShortComplex.mapHomologyIso_comp_inv (K.sc i) F G)

/-- The two-stage exact-coefficient comparison commutes with an actual complex
map `u : K ⟶ L`. This square retains the original map on homology, rather than
an independently supplied source-comparison morphism. -/
@[reassoc]
theorem comparison_comp_source {K L : HomologicalComplex C c} (u : K ⟶ L) (i : ι) :
    homologyMap ((G.mapHomologicalComplex c).map
        ((F.mapHomologicalComplex c).map u)) i ≫
      ((((F.mapHomologicalComplex c).obj L).sc i).mapHomologyIso G).hom ≫
        G.map ((L.sc i).mapHomologyIso F).hom =
      ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).hom ≫
        G.map ((K.sc i).mapHomologyIso F).hom ≫ G.map (F.map (homologyMap u i)) := by
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C c i).map u) (F ⋙ G)
  change homologyMap ((G.mapHomologicalComplex c).map
      ((F.mapHomologicalComplex c).map u)) i ≫
        ((L.sc i).mapHomologyIso (F ⋙ G)).hom =
      ((K.sc i).mapHomologyIso (F ⋙ G)).hom ≫ G.map (F.map (homologyMap u i)) at h
  simpa only [ShortComplex.mapHomologyIso_comp_hom, assoc] using h

section FirstCoefficient

variable (F' : C ⥤ D) [F'.Additive]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] (τ : F ⟶ F')

/-- A transformation of the first coefficient commutes with the two-stage
comparison after applying the second exact coefficient. The transformation
`τ` is arbitrary; its actual component on the original homology object occurs
under `G.map`, so no invertibility or monicity of `τ` is required. -/
@[reassoc]
theorem comparison_first_coefficient (K : HomologicalComplex C c) (i : ι) :
    homologyMap (((whiskerRight τ G).mapHomologicalComplex c).app K) i ≫
      ((((F'.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).hom ≫
        G.map ((K.sc i).mapHomologyIso F').hom =
      ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).hom ≫
        G.map ((K.sc i).mapHomologyIso F).hom ≫ G.map (τ.app (K.homology i)) := by
  have h := (ShortComplex.LeftHomologyMapData.natTransApp
    (K.sc i).homologyData.left (whiskerRight τ G)).homologyMap_comm
  change homologyMap (((whiskerRight τ G).mapHomologicalComplex c).app K) i ≫
      ((K.sc i).mapHomologyIso (F' ⋙ G)).hom =
    ((K.sc i).mapHomologyIso (F ⋙ G)).hom ≫ G.map (τ.app (K.homology i)) at h
  simpa only [ShortComplex.mapHomologyIso_comp_hom, assoc] using h

end FirstCoefficient

section SecondCoefficient

variable (G' : D ⥤ E) [G'.Additive]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] (υ : G ⟶ G')

/-- A transformation of the second coefficient commutes with the two-stage
comparison. Its component is evaluated at `F.obj (K.homology i)`, the actual
original homology object under the first coefficient; the second-stage map
on complex homology remains the native image of `whiskerLeft F υ`. -/
@[reassoc]
theorem comparison_second_coefficient (K : HomologicalComplex C c) (i : ι) :
    homologyMap (((whiskerLeft F υ).mapHomologicalComplex c).app K) i ≫
      ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G').hom ≫
        G'.map ((K.sc i).mapHomologyIso F).hom =
      ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).hom ≫
        G.map ((K.sc i).mapHomologyIso F).hom ≫ υ.app (F.obj (K.homology i)) := by
  have h := (ShortComplex.LeftHomologyMapData.natTransApp
    (K.sc i).homologyData.left (whiskerLeft F υ)).homologyMap_comm
  change homologyMap (((whiskerLeft F υ).mapHomologicalComplex c).app K) i ≫
      ((K.sc i).mapHomologyIso (F ⋙ G')).hom =
    ((K.sc i).mapHomologyIso (F ⋙ G)).hom ≫ υ.app (F.obj (K.homology i)) at h
  simpa only [ShortComplex.mapHomologyIso_comp_hom, assoc] using h

end SecondCoefficient

section BothCoefficients

variable (F' : C ⥤ D) [F'.Additive]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] (τ : F ⟶ F')
  (G' : D ⥤ E) [G'.Additive]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] (υ : G ⟶ G')

/-- Simultaneously changing both exact coefficients gives the actual horizontal
coefficient rectangle on original homology: first `G.map (τ.app HⁱK)`, then
`υ.app (F'.obj HⁱK)`. The map on complexes is the native transformation
`whiskerRight τ G ≫ whiskerLeft F' υ`, with no desired square supplied as data. -/
@[reassoc]
theorem comparison_joint_coefficient (K : HomologicalComplex C c) (i : ι) :
    homologyMap (((whiskerRight τ G ≫ whiskerLeft F' υ).mapHomologicalComplex c).app K) i ≫
      ((((F'.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G').hom ≫
        G'.map ((K.sc i).mapHomologyIso F').hom =
      ((((F.mapHomologicalComplex c).obj K).sc i).mapHomologyIso G).hom ≫
        G.map ((K.sc i).mapHomologyIso F).hom ≫
          G.map (τ.app (K.homology i)) ≫ υ.app (F'.obj (K.homology i)) := by
  have h := (ShortComplex.LeftHomologyMapData.natTransApp
    (K.sc i).homologyData.left (whiskerRight τ G ≫ whiskerLeft F' υ)).homologyMap_comm
  change homologyMap
      (((whiskerRight τ G ≫ whiskerLeft F' υ).mapHomologicalComplex c).app K) i ≫
        ((K.sc i).mapHomologyIso (F' ⋙ G')).hom =
      ((K.sc i).mapHomologyIso (F ⋙ G)).hom ≫
        (G.map (τ.app (K.homology i)) ≫ υ.app (F'.obj (K.homology i))) at h
  simpa only [ShortComplex.mapHomologyIso_comp_hom, assoc] using h

/-- The two orders of changing the coefficient functors agree at the original
homology object. This is the naturality of `υ` on the actual morphism
`τ.app (K.homology i)`; neither transformation is assumed invertible. -/
@[reassoc]
theorem coefficient_order_interchange (K : HomologicalComplex C c) (i : ι) :
    G.map (τ.app (K.homology i)) ≫ υ.app (F'.obj (K.homology i)) =
      υ.app (F.obj (K.homology i)) ≫ G'.map (τ.app (K.homology i)) :=
  υ.naturality (τ.app (K.homology i))

end BothCoefficients

end HomologicalComplex.NativeHomologyComposition
