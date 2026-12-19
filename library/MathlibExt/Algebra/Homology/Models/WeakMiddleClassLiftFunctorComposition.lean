/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleHomotopyClassLifts

/-!
# Native coefficient-functor composition for actual reverse-map class lifts

The existing native complex-composition Iso identifies two successive additive
coefficient images with the composite image. Original reverse-map naturality
gives the actual class square, and original second-row-map naturality retains
kernel classes through that native comparison.

An original middle chain homotopy gives the corresponding explicit composite-
coefficient preimage. Neither coefficient is required to preserve original
homology or exactness, and no new comparison Iso is constructed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD uR vM

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {R : Type uR} [Ring R]
  (S : ShortComplex (HomologicalComplex C c))
  (r : S.X₂ ⟶ S.X₁)
  (F : C ⥤ D) (G : D ⥤ ModuleCat.{vM} R) [F.Additive] [G.Additive] (i : ι)

/-- The original reverse-map class image commutes with the existing native
complex-composition comparison. Naturality on the original reverse cochain
map proves the actual homology square; no preserved original homology or
expected coefficient-comparison Iso is an input. -/
theorem reverse_class_functor_composition
    (x : ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj S.X₂)).homology i) :
    homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.app S.X₁) i
      (homologyMap ((G.mapHomologicalComplex c).map ((F.mapHomologicalComplex c).map r)) i x) =
    homologyMap (((F ⋙ G).mapHomologicalComplex c).map r) i
      (homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app S.X₂) i x) := by
  have hh := congrArg (fun q => homologyMap q i)
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.naturality r)
  have square :
      homologyMap ((G.mapHomologicalComplex c).map ((F.mapHomologicalComplex c).map r)) i ≫
        homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
          (Iso.refl (F ⋙ G)) c).hom.app S.X₁) i =
      homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app S.X₂) i ≫
        homologyMap (((F ⋙ G).mapHomologicalComplex c).map r) i := by
    simpa only [homologyMap_comp] using hh
  exact ConcreteCategory.congr_hom square x

/-- An actual kernel class in the twice-mapped image remains a kernel class
under the native composite-coefficient comparison. This uses original second
row-map naturality and the comparison's actual native homology map, without
exactness or kernel preservation assumed on either coefficient. -/
theorem kernel_class_functor_composition_zero
    (x : ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj S.X₂)).homology i)
    (hx : homologyMap ((G.mapHomologicalComplex c).map
      ((F.mapHomologicalComplex c).map S.g)) i x = 0) :
    homologyMap (((F ⋙ G).mapHomologicalComplex c).map S.g) i
      (homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app S.X₂) i x) = 0 := by
  have hh := congrArg (fun q => homologyMap q i)
    ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.naturality S.g)
  have square :
      homologyMap ((G.mapHomologicalComplex c).map ((F.mapHomologicalComplex c).map S.g)) i ≫
        homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
          (Iso.refl (F ⋙ G)) c).hom.app S.X₃) i =
      homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app S.X₂) i ≫
        homologyMap (((F ⋙ G).mapHomologicalComplex c).map S.g) i := by
    simpa only [homologyMap_comp] using hh
  have value := ConcreteCategory.congr_hom square x
  simpa only [hx, map_zero] using value.symm

/-- An original middle chain homotopy gives an explicit preimage of the
native compared kernel class under the composite coefficient's first map.
The actual twice-mapped reverse-map class is transported by the native
comparison, without a chosen composite lift or coefficient-exactness premise. -/
theorem kernel_class_lift_functor_composition
    (s : S.X₃ ⟶ S.X₂) (h : Homotopy (r ≫ S.f + S.g ≫ s) (𝟙 S.X₂))
    (x : ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj S.X₂)).homology i)
    (hx : homologyMap ((G.mapHomologicalComplex c).map
      ((F.mapHomologicalComplex c).map S.g)) i x = 0) :
    homologyMap (((F ⋙ G).mapHomologicalComplex c).map S.f) i
      (homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
        (Iso.refl (F ⋙ G)) c).hom.app S.X₁) i
        (homologyMap ((G.mapHomologicalComplex c).map
          ((F.mapHomologicalComplex c).map r)) i x)) =
    homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.app S.X₂) i x := by
  rw [reverse_class_functor_composition S r F G i x]
  exact weak_middle_kernel_class_lift S r s h (F ⋙ G) i
    (homologyMap ((Functor.mapHomologicalComplexCompIso (F := F) (G := G)
      (Iso.refl (F ⋙ G)) c).hom.app S.X₂) i x)
    (kernel_class_functor_composition_zero S F G i x hx)

end HomologicalComplex.NativeHomotopyModels
