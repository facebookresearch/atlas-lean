/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivCoefficientSquares

/-!
# Successive actual homotopy models under additive coefficients

The native transitive homotopy equivalence composes the two original forward
chain maps, and composes the inverse maps in reverse order. Applying arbitrary
additive coefficients and native image homology therefore gives successive
model readers in their original order. Three stages retain the same actual
chain maps, and arbitrary coefficient transformations respect that order.

No new model or homology-comparison Iso is defined. The input equivalences are
actual supplied HomotopyEquiv data, the shape is arbitrary, and only local
image-homology objects are required; no exact coefficient or KI premise occurs.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
  {K L M : HomologicalComplex C c}
  (e : HomotopyEquiv K L) (e' : HomotopyEquiv L M) (i : ι)
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [((F.mapHomologicalComplex c).obj L).HasHomology i]
  [((F.mapHomologicalComplex c).obj M).HasHomology i]

/-- Two actual successive homotopy models give the original composition of
their native image-homology Isos after an arbitrary additive coefficient.
The native transitive equivalence retains `e.hom ≫ e'.hom` and the reverse
inverse order, without an assumed homology-reader composition square. -/
theorem successive_modelIso :
    (F.mapHomotopyEquiv (e.trans e')).toHomologyIso i =
      (F.mapHomotopyEquiv e).toHomologyIso i ≪≫
        (F.mapHomotopyEquiv e').toHomologyIso i := by
  apply Iso.ext
  change homologyMap ((F.mapHomologicalComplex c).map (e.hom ≫ e'.hom)) i =
    homologyMap ((F.mapHomologicalComplex c).map e.hom) i ≫
      homologyMap ((F.mapHomologicalComplex c).map e'.hom) i
  rw [(F.mapHomologicalComplex c).map_comp, homologyMap_comp]

/-- The forward successive model reader first uses the original first-stage
chain map and then the second-stage chain map in image homology. This is the
hom of the actual native Iso composition, not a proposed comparison factory. -/
@[reassoc]
theorem successive_model_hom :
    ((F.mapHomotopyEquiv (e.trans e')).toHomologyIso i).hom =
      ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
        ((F.mapHomotopyEquiv e').toHomologyIso i).hom :=
  congrArg Iso.hom (successive_modelIso F e e' i)

/-- The inverse successive model reader uses the second original inverse
before the first. Both inverses are the native homology images of the actual
mapped HomotopyEquiv, with no coefficient inverse or exactness assumption. -/
@[reassoc]
theorem successive_model_inv :
    ((F.mapHomotopyEquiv (e.trans e')).toHomologyIso i).inv =
      ((F.mapHomotopyEquiv e').toHomologyIso i).inv ≫
        ((F.mapHomotopyEquiv e).toHomologyIso i).inv :=
  congrArg Iso.inv (successive_modelIso F e e' i)

section ThreeModels

variable {N : HomologicalComplex C c} (e'' : HomotopyEquiv M N)
  [((F.mapHomologicalComplex c).obj N).HasHomology i]

/-- Three supplied successive model equivalences read the image homology in
their original forward order. The native transitive model keeps all original
chain maps, and every coefficient-image homology is only assumed locally. -/
@[reassoc]
theorem successive_three_hom :
    ((F.mapHomotopyEquiv ((e.trans e').trans e'')).toHomologyIso i).hom =
      ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
        ((F.mapHomotopyEquiv e').toHomologyIso i).hom ≫
          ((F.mapHomotopyEquiv e'').toHomologyIso i).hom := by
  rw [successive_model_hom F (e.trans e') e'' i,
    successive_model_hom F e e' i, assoc]

/-- The inverse reader of three actual successive models has reverse stage
order. No chosen inverse composition or homology compatibility is supplied;
the formula is the inverse of the earned native three-stage model Iso. -/
@[reassoc]
theorem successive_three_inv :
    ((F.mapHomotopyEquiv ((e.trans e').trans e'')).toHomologyIso i).inv =
      ((F.mapHomotopyEquiv e'').toHomologyIso i).inv ≫
        ((F.mapHomotopyEquiv e').toHomologyIso i).inv ≫
          ((F.mapHomotopyEquiv e).toHomologyIso i).inv := by
  rw [successive_model_inv F (e.trans e') e'' i,
    successive_model_inv F e e' i]

end ThreeModels

section CoefficientTransport

variable (G : C ⥤ D) [G.Additive]
  [((G.mapHomologicalComplex c).obj K).HasHomology i]
  [((G.mapHomologicalComplex c).obj L).HasHomology i]
  [((G.mapHomologicalComplex c).obj M).HasHomology i]

/-- Arbitrary coefficient transport respects the two actual successive model
readers. The transformation components are evaluated on the original first and
last model complexes; the intermediate coefficient square is earned from its
own native model Iso, with no invertible-transformation condition. -/
@[reassoc]
theorem successive_coefficient_hom (τ : F ⟶ G) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).hom ≫
      ((F.mapHomotopyEquiv e').toHomologyIso i).hom ≫
        homologyMap ((τ.mapHomologicalComplex c).app M) i =
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫
      ((G.mapHomotopyEquiv e).toHomologyIso i).hom ≫
        ((G.mapHomotopyEquiv e').toHomologyIso i).hom := by
  have h := coefficient_hom F G (e.trans e') i τ
  simpa only [successive_model_hom, assoc] using h

/-- The inverse coefficient square respects the original reverse order of
two successive native model inverses. Additivity and local image homologies
suffice even for nonexact coefficients and noninvertible transformations. -/
@[reassoc]
theorem successive_coefficient_inv (τ : F ⟶ G) :
    ((F.mapHomotopyEquiv e').toHomologyIso i).inv ≫
      ((F.mapHomotopyEquiv e).toHomologyIso i).inv ≫
        homologyMap ((τ.mapHomologicalComplex c).app K) i =
    homologyMap ((τ.mapHomologicalComplex c).app M) i ≫
      ((G.mapHomotopyEquiv e').toHomologyIso i).inv ≫
        ((G.mapHomotopyEquiv e).toHomologyIso i).inv := by
  have h := coefficient_inv F G (e.trans e') i τ
  simpa only [successive_model_inv, assoc] using h

end CoefficientTransport

end HomologicalComplex.NativeHomotopyModels
