/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakHomotopyModelDiagrams
public import MathlibExt.Algebra.Homology.Models.HomotopyEquivWeakSourceSquares

/-!
# Original source transformations of weak homotopy-model diagrams

Two arbitrary indexed diagrams carry supplied pointwise homotopy equivalences
and chain homotopies for their original naturality squares. Actual natural
transformations between the source diagrams commute with these model maps up to
an additional supplied pointwise chain homotopy. Their image-homology diagram
squares follow from the native mapped homotopy equivalences.

The coefficient transformation may be noninvertible. Its forward and inverse
mixed squares retain the original source transformations, and successive source
transformations keep their stated order. No desired homology square, coefficient
exactness, preferred model or new homology-comparison construction is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uJ vJ uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {J : Type uJ} [Category.{vJ} J] {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (K L K' L' : J ⥤ HomologicalComplex C c)
  (e : ∀ j, HomotopyEquiv (K.obj j) (L.obj j))
  (e' : ∀ j, HomotopyEquiv (K'.obj j) (L'.obj j))
  (h : ∀ {j j'} (f : j ⟶ j'),
    Homotopy (K.map f ≫ (e j').hom) ((e j).hom ≫ L.map f))
  (h' : ∀ {j j'} (f : j ⟶ j'),
    Homotopy (K'.map f ≫ (e' j').hom) ((e' j).hom ≫ L'.map f))
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- Actual source transformations between two weak homotopy-model diagrams
give the forward image-homology square. Its component compatibility is supplied
as a homotopy of the original chain maps; native mapped homotopy equivalence
earns the model Isos, without an expected homology-naturality premise. -/
@[reassoc]
theorem imageModelDiagramIso_source_hom (a : K ⟶ K') (b : L ⟶ L')
    (square : ∀ j, Homotopy ((e j).hom ≫ b.app j) (a.app j ≫ (e' j).hom)) :
    (imageModelDiagramIso K L e h F i).hom ≫
      whiskerRight b (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) =
    whiskerRight a (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
      (imageModelDiagramIso K' L' e' h' F i).hom := by
  ext j
  exact weak_source_hom F (e j) (e' j) i (a.app j) (b.app j) (square j)

/-- The same actual source transformations give the inverse model-diagram
rectangle. Cancellation of the native pointwise model Isos derives the inverse
order from the original forward chain homotopies, so no compatible inverse
chain square or coefficient-preservation condition is supplied separately. -/
@[reassoc]
theorem imageModelDiagramIso_source_inv (a : K ⟶ K') (b : L ⟶ L')
    (square : ∀ j, Homotopy ((e j).hom ≫ b.app j) (a.app j ≫ (e' j).hom)) :
    whiskerRight b (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
      (imageModelDiagramIso K' L' e' h' F i).inv =
    (imageModelDiagramIso K L e h F i).inv ≫
      whiskerRight a (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) := by
  ext j
  exact weak_source_inv F (e j) (e' j) i (a.app j) (b.app j) (square j)

section MixedCoefficient

variable (G : C ⥤ D) [G.Additive]

/-- A noninvertible coefficient transformation and the original pointwise
source homotopies give the forward mixed diagram rectangle. Coefficients act
on the old source and target complexes before the second coefficient's actual
source transformations; all model maps remain the native component Isos. -/
@[reassoc]
theorem imageModelDiagramIso_mixed_source_hom (τ : F ⟶ G) (a : K ⟶ K') (b : L ⟶ L')
    (square : ∀ j, Homotopy ((e j).hom ≫ b.app j) (a.app j ≫ (e' j).hom)) :
    (imageModelDiagramIso K L e h F i).hom ≫
      whiskerRight (whiskerLeft L (τ.mapHomologicalComplex c)) (homologyFunctor D c i) ≫
        whiskerRight b (G.mapHomologicalComplex c ⋙ homologyFunctor D c i) =
    whiskerRight (whiskerLeft K (τ.mapHomologicalComplex c)) (homologyFunctor D c i) ≫
      whiskerRight a (G.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
        (imageModelDiagramIso K' L' e' h' G i).hom := by
  ext j
  exact mixed_weak_source_hom F (e j) (e' j) i G τ
    (a.app j) (b.app j) (square j)

/-- The inverse mixed rectangle uses the original coefficient transformation
before the second coefficient's retained-model source transformation. The
native inverse model maps then give the corresponding original-source order;
neither coefficient invertibility nor expected image-homology Isos are inputs. -/
@[reassoc]
theorem imageModelDiagramIso_mixed_source_inv (τ : F ⟶ G) (a : K ⟶ K') (b : L ⟶ L')
    (square : ∀ j, Homotopy ((e j).hom ≫ b.app j) (a.app j ≫ (e' j).hom)) :
    whiskerRight (whiskerLeft L (τ.mapHomologicalComplex c)) (homologyFunctor D c i) ≫
      whiskerRight b (G.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
        (imageModelDiagramIso K' L' e' h' G i).inv =
    (imageModelDiagramIso K L e h F i).inv ≫
      whiskerRight (whiskerLeft K (τ.mapHomologicalComplex c)) (homologyFunctor D c i) ≫
        whiskerRight a (G.mapHomologicalComplex c ⋙ homologyFunctor D c i) := by
  ext j
  exact mixed_weak_source_inv F (e j) (e' j) i G τ
    (a.app j) (b.app j) (square j)

end MixedCoefficient

section SuccessiveSources

variable (K'' L'' : J ⥤ HomologicalComplex C c)
  (e'' : ∀ j, HomotopyEquiv (K''.obj j) (L''.obj j))
  (h'' : ∀ {j j'} (f : j ⟶ j'),
    Homotopy (K''.map f ≫ (e'' j').hom) ((e'' j).hom ≫ L''.map f))

/-- Successive actual source transformations preserve their original forward
order in the model-diagram square. Each stage supplies only its own original
chain homotopy; the final homology square follows by composing the two earned
native-model squares, without assuming a composite homology compatibility. -/
@[reassoc]
theorem imageModelDiagramIso_successive_source_hom
    (a : K ⟶ K') (b : L ⟶ L') (a' : K' ⟶ K'') (b' : L' ⟶ L'')
    (square : ∀ j, Homotopy ((e j).hom ≫ b.app j) (a.app j ≫ (e' j).hom))
    (square' : ∀ j, Homotopy ((e' j).hom ≫ b'.app j) (a'.app j ≫ (e'' j).hom)) :
    (imageModelDiagramIso K L e h F i).hom ≫
      whiskerRight b (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
        whiskerRight b' (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) =
    whiskerRight a (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
      whiskerRight a' (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
        (imageModelDiagramIso K'' L'' e'' h'' F i).hom := by
  rw [imageModelDiagramIso_source_hom_assoc K L K' L' e e' h h' F i a b square,
    imageModelDiagramIso_source_hom K' L' K'' L'' e' e'' h' h'' F i a' b' square']

/-- Inverse transport of successive original source transformations keeps
their stated source-map order and the native inverse model at the final end.
Two original chain homotopies suffice; inverse-square premises and coefficient
exactness are absent, including for unbounded shapes and noninvertible maps. -/
@[reassoc]
theorem imageModelDiagramIso_successive_source_inv
    (a : K ⟶ K') (b : L ⟶ L') (a' : K' ⟶ K'') (b' : L' ⟶ L'')
    (square : ∀ j, Homotopy ((e j).hom ≫ b.app j) (a.app j ≫ (e' j).hom))
    (square' : ∀ j, Homotopy ((e' j).hom ≫ b'.app j) (a'.app j ≫ (e'' j).hom)) :
    whiskerRight b (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
      whiskerRight b' (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
        (imageModelDiagramIso K'' L'' e'' h'' F i).inv =
    (imageModelDiagramIso K L e h F i).inv ≫
      whiskerRight a (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) ≫
        whiskerRight a' (F.mapHomologicalComplex c ⋙ homologyFunctor D c i) := by
  rw [imageModelDiagramIso_source_inv K' L' K'' L'' e' e'' h' h'' F i a' b' square']
  rw [← Category.assoc,
    imageModelDiagramIso_source_inv K L K' L' e e' h h' F i a b square, Category.assoc]

end SuccessiveSources

end HomologicalComplex.NativeHomotopyModels
