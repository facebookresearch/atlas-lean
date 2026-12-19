/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivChoiceCoherence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Image-homology diagrams of weakly natural actual homotopy models

An arbitrary source category indexes original complex models. Each index has
an actual supplied homotopy equivalence, and its original naturality square
may commute up to a supplied chain homotopy. The native mapped model homology
Isos then form a natural Iso of the actual image-homology diagrams.

This is a consumer diagram assembled from native component Isos, not a new
homology-comparison construction or model-existence factory. Arbitrary additive
coefficients and noninvertible coefficient transformations give the original
forward/inverse diagram rectangles. All index categories and shapes are allowed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uJ vJ uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {J : Type uJ} [Category.{vJ} J] {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (K L : J ⥤ HomologicalComplex C c)
  (e : ∀ j, HomotopyEquiv (K.obj j) (L.obj j))
  (h : ∀ {j j'} (f : j ⟶ j'), Homotopy (K.map f ≫ (e j').hom) ((e j).hom ≫ L.map f))
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- Actual weakly natural homotopy models give a natural Iso of coefficient-
image homology diagrams. The components are the native homology Isos of the
actual mapped equivalences, while naturality is earned from the supplied chain
homotopies. No coefficient-exactness or expected diagram Iso is an assumption. -/
def imageModelDiagramIso :
    K ⋙ F.mapHomologicalComplex c ⋙ homologyFunctor D c i ≅
      L ⋙ F.mapHomologicalComplex c ⋙ homologyFunctor D c i :=
  NatIso.ofComponents (fun j => (F.mapHomotopyEquiv (e j)).toHomologyIso i)
    (by
      intro j j' f
      have hh := (F.mapHomotopy (h f)).homologyMap_eq i
      simpa only [Functor.map_comp, homologyMap_comp] using hh)

/-- The forward component of the image model diagram is the homology map of
the actual coefficient image of the original model projection. The statement
retains the native component, verifying the consumer diagram's original maps
without a separately supplied homology-comparison reader. -/
theorem imageModelDiagramIso_hom_app (j : J) :
    (imageModelDiagramIso K L e h F i).hom.app j =
      homologyMap ((F.mapHomologicalComplex c).map (e j).hom) i := rfl

/-- The inverse component is the homology map of the actual image of the
original inverse model chain map. It is the earned native inverse, not an
additional pointwise inverse-data or projective/injective-image premise. -/
theorem imageModelDiagramIso_inv_app (j : J) :
    (imageModelDiagramIso K L e h F i).inv.app j =
      homologyMap ((F.mapHomologicalComplex c).map (e j).inv) i := rfl

section ArbitraryCoefficient

variable (G : C ⥤ D) [G.Additive]

/-- A noninvertible coefficient transformation gives the forward rectangle
of actual image-homology model diagrams. The coefficient components act on the
original indexed complexes; naturality of the native mapped equivalence proves
the square pointwise, with no exact or faithful coefficient assumption. -/
theorem imageModelDiagramIso_coefficient_hom (τ : F ⟶ G) :
    (imageModelDiagramIso K L e h F i).hom ≫
      whiskerRight (whiskerLeft L (τ.mapHomologicalComplex c)) (homologyFunctor D c i) =
    whiskerRight (whiskerLeft K (τ.mapHomologicalComplex c)) (homologyFunctor D c i) ≫
      (imageModelDiagramIso K L e h G i).hom := by
  ext j
  exact coefficient_hom F G (e j) i τ

/-- The inverse model-diagram coefficient rectangle uses the actual inverse
chain map at every source index. Its original component order is inherited
from the native image-homology Isos; coefficient invertibility is not required. -/
theorem imageModelDiagramIso_coefficient_inv (τ : F ⟶ G) :
    (imageModelDiagramIso K L e h F i).inv ≫
      whiskerRight (whiskerLeft K (τ.mapHomologicalComplex c)) (homologyFunctor D c i) =
    whiskerRight (whiskerLeft L (τ.mapHomologicalComplex c)) (homologyFunctor D c i) ≫
      (imageModelDiagramIso K L e h G i).inv := by
  ext j
  exact coefficient_inv F G (e j) i τ

end ArbitraryCoefficient

section ActualModelChoice

variable (e' : ∀ j, HomotopyEquiv (K.obj j) (L.obj j))
  (h' : ∀ {j j'} (f : j ⟶ j'), Homotopy (K.map f ≫ (e' j').hom) ((e' j).hom ≫ L.map f))

/-- Pointwise homotopies of the original forward model maps identify the
two actual image-homology diagram Isos. Naturality witnesses remain part of
the supplied weak source diagrams; no global preferred-model choice or
pointwise homology-outcome equality is assumed. -/
theorem imageModelDiagramIso_choice
    (choice : ∀ j, Homotopy (e j).hom (e' j).hom) :
    imageModelDiagramIso K L e h F i = imageModelDiagramIso K L e' h' F i := by
  apply Iso.ext
  ext j
  exact congrArg Iso.hom (modelIso_eq_of_forward_homotopy F (e j) (e' j) i (choice j))

end ActualModelChoice

end HomologicalComplex.NativeHomotopyModels
