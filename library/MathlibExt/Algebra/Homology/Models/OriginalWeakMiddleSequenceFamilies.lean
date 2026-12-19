/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleHomotopyClassLifts

/-!
# Arbitrarily indexed original weak-middle sequence families

An arbitrary category indexes original short complexes of complexes. Natural
reverse cochain maps and pointwise original middle homotopies give exact native
coefficient-homology rows. Their explicit class preimages retain naturality
under every original indexing arrow.

This uses the actual indexed source morphisms and original reverse maps, not a
preferred family of homology lifts or an expected natural comparison Iso.
Complex shapes, coefficient categories and indexing worlds are independent.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uJ vJ uι uC vC uD vD uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {J : Type uJ} [Category.{vJ} J] {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  (S : J ⥤ ShortComplex (HomologicalComplex C c))
  (r : S ⋙ (ShortComplex.π₂ : ShortComplex (HomologicalComplex C c) ⥤ _) ⟶ S ⋙ ShortComplex.π₁)
  (s : S ⋙ (ShortComplex.π₃ : ShortComplex (HomologicalComplex C c) ⥤ _) ⟶ S ⋙ ShortComplex.π₂)
  (h : ∀ j, Homotopy (r.app j ≫ (S.obj j).f + (S.obj j).g ≫ s.app j) (𝟙 (S.obj j).X₂))

section GeneralCoefficient

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- Every original indexed weak-middle row is exact in coefficient-image
homology. The supplied homotopies are pointwise original chain homotopies;
native mapped homology and the middle criterion earn exactness, without an
exact coefficient or expected indexing-family comparison. -/
theorem original_family_image_homology_exact (j : J) :
    ((S.obj j).map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact :=
  image_homology_exact_of_weak_middle (S.obj j) (r.app j) (s.app j) (h j) F i

end GeneralCoefficient

section ModuleCoefficient

variable {R : Type uR} [Ring R]
  (F : C ⥤ ModuleCat.{vM} R) [F.Additive] (i : ι)

/-- The original reverse-map homology image is an actual class lift at every
source index. The pointwise original middle homotopy proves its preimage
equation; no family of chosen homology witnesses or coefficient-exactness
hypothesis is supplied. -/
theorem original_family_kernel_class_lift (j : J)
    (x : ((F.mapHomologicalComplex c).obj (S.obj j).X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map (S.obj j).g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map (S.obj j).f) i
      (homologyMap ((F.mapHomologicalComplex c).map (r.app j)) i x) = x :=
  weak_middle_kernel_class_lift (S.obj j) (r.app j) (s.app j) (h j) F i x hx

/-- An original indexing arrow carries an actual kernel class to a kernel
class in the target row. The original short-complex source square supplies
its homology naturality, with no kernel-preservation or faithful coefficient
assumption introduced. -/
theorem original_family_index_kernel_zero {j j' : J} (f : j ⟶ j')
    (x : ((F.mapHomologicalComplex c).obj (S.obj j).X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map (S.obj j).g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map (S.obj j').g) i
      (homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₂) i x) = 0 := by
  have hh := congrArg (fun q => homologyMap ((F.mapHomologicalComplex c).map q) i)
    (S.map f).comm₂₃
  have square : homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₂) i ≫
      homologyMap ((F.mapHomologicalComplex c).map (S.obj j').g) i =
    homologyMap ((F.mapHomologicalComplex c).map (S.obj j).g) i ≫
      homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₃) i := by
    simpa only [Functor.map_comp, homologyMap_comp] using hh
  simpa only [hx, map_zero] using ConcreteCategory.congr_hom square x

/-- The actual reverse-map class preimage commutes with every original
indexing arrow. Naturality of the original reverse cochain transformation
earns the native homology equation, without an assumed natural class-lift family
or invertible source arrow. -/
theorem original_family_reverse_index_naturality {j j' : J} (f : j ⟶ j')
    (x : ((F.mapHomologicalComplex c).obj (S.obj j).X₂).homology i) :
    homologyMap ((F.mapHomologicalComplex c).map (r.app j')) i
      (homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₂) i x) =
    homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₁) i
      (homologyMap ((F.mapHomologicalComplex c).map (r.app j)) i x) := by
  have hh := congrArg (fun q => homologyMap ((F.mapHomologicalComplex c).map q) i)
    (r.naturality f)
  have square : homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₂) i ≫
      homologyMap ((F.mapHomologicalComplex c).map (r.app j')) i =
    homologyMap ((F.mapHomologicalComplex c).map (r.app j)) i ≫
      homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₁) i := by
    simpa only [Functor.map_comp, homologyMap_comp] using hh
  exact ConcreteCategory.congr_hom square x

/-- The original indexed source map carries the actual reverse-map lift to
a preimage of the transported kernel class. The pointwise original middle
homotopy and original reverse-map naturality prove this jointly, with no
comparison-Iso or coefficient-exactness premise. -/
theorem original_family_index_kernel_class_lift {j j' : J} (f : j ⟶ j')
    (x : ((F.mapHomologicalComplex c).obj (S.obj j).X₂).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex c).map (S.obj j).g) i x = 0) :
    homologyMap ((F.mapHomologicalComplex c).map (S.obj j').f) i
      (homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₁) i
        (homologyMap ((F.mapHomologicalComplex c).map (r.app j)) i x)) =
    homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₂) i x := by
  rw [← original_family_reverse_index_naturality S r F i f x]
  exact original_family_kernel_class_lift S r s h F i j'
    (homologyMap ((F.mapHomologicalComplex c).map (S.map f).τ₂) i x)
    (original_family_index_kernel_zero S F i f x hx)

end ModuleCoefficient

end HomologicalComplex.NativeHomotopyModels
