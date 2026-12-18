/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleShortExactTriangle
public import Mathlib.CategoryTheory.Triangulated.Functor

/-! # Original short-exact morphisms in the native bounded-below single triangle -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T)

/-- The original native single-triangle morphism lifts through the fully faithful
bounded-below inclusion, using the original single-triangle comparison isomorphisms. -/
def nativeSingleTrianglePlusMap : hS.nativeSingleTrianglePlus ⟶ hT.nativeSingleTrianglePlus :=
  DerivedCategory.Plus.ι.mapTriangle.preimage
    (hS.nativeSingleTrianglePlusIso.hom ≫ singleTriangle.map hS hT f ≫
      hT.nativeSingleTrianglePlusIso.inv)

/-- The lift has exactly the original native single-triangle morphism as its image. -/
theorem nativeSingleTrianglePlusMap_image :
    DerivedCategory.Plus.ι.mapTriangle.map (nativeSingleTrianglePlusMap hS hT f) =
      hS.nativeSingleTrianglePlusIso.hom ≫ singleTriangle.map hS hT f ≫
        hT.nativeSingleTrianglePlusIso.inv :=
  Functor.map_preimage _ _

/-- The first component is the original single image of the first short-complex component. -/
@[simp]
theorem nativeSingleTrianglePlusMap_hom₁ :
    (nativeSingleTrianglePlusMap hS hT f).hom₁ =
      (DerivedCategory.Plus.singleFunctor C 0).map f.τ₁ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h := congrArg (fun a => a.hom₁) (nativeSingleTrianglePlusMap_image hS hT f)
  change DerivedCategory.Plus.ι.map (nativeSingleTrianglePlusMap hS hT f).hom₁ =
    (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₁ ≫
      (DerivedCategory.singleFunctor C 0).map f.τ₁ ≫
        (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₁ at h
  rw [h]
  simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using
    congrArg (fun a => a ≫ (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₁)
      ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality f.τ₁).symm

/-- The second component is the original single image of the middle short-complex component. -/
@[simp]
theorem nativeSingleTrianglePlusMap_hom₂ :
    (nativeSingleTrianglePlusMap hS hT f).hom₂ =
      (DerivedCategory.Plus.singleFunctor C 0).map f.τ₂ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h := congrArg (fun a => a.hom₂) (nativeSingleTrianglePlusMap_image hS hT f)
  change DerivedCategory.Plus.ι.map (nativeSingleTrianglePlusMap hS hT f).hom₂ =
    (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₂ ≫
      (DerivedCategory.singleFunctor C 0).map f.τ₂ ≫
        (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₂ at h
  rw [h]
  simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using
    congrArg (fun a => a ≫ (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₂)
      ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality f.τ₂).symm

/-- The third component is the original single image of the final short-complex component. -/
@[simp]
theorem nativeSingleTrianglePlusMap_hom₃ :
    (nativeSingleTrianglePlusMap hS hT f).hom₃ =
      (DerivedCategory.Plus.singleFunctor C 0).map f.τ₃ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h := congrArg (fun a => a.hom₃) (nativeSingleTrianglePlusMap_image hS hT f)
  change DerivedCategory.Plus.ι.map (nativeSingleTrianglePlusMap hS hT f).hom₃ =
    (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₃ ≫
      (DerivedCategory.singleFunctor C 0).map f.τ₃ ≫
        (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₃ at h
  rw [h]
  simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using
    congrArg (fun a => a ≫ (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₃)
      ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality f.τ₃).symm

end CategoryTheory.ShortComplex.ShortExact
