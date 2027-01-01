/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompression
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact functors on cyclic compression

Let C and D be abelian categories and let F : C ⥤ D be additive and preserve
finite limits and finite colimits. For i : X ⟶ X, j : X ⟶ Y and k : Y ⟶ X
with zero consecutive composites, the kernel and cokernel comparisons give
an isomorphism from F of the compressed short complex to the compression
of F.map i, F.map j and F.map k.

This isomorphism preserves the original projection and inclusion and is
natural in commuting maps of the cyclic data. If the three original
consecutive pairs are exact, the mapped compression is short exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.CyclicCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (i : X ⟶ X) (j : X ⟶ Y) (k : Y ⟶ X)
  (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0)

local notation "S" => compressed i j k hij hjk hki
local notation "SF" => compressed (Functor.map F i) (Functor.map F j) (Functor.map F k)
  (Eq.trans (Eq.symm (Functor.map_comp F i j))
    (Eq.trans (congrArg (Functor.map F) hij) (Functor.map_zero F _ _)))
  (Eq.trans (Eq.symm (Functor.map_comp F j k))
    (Eq.trans (congrArg (Functor.map F) hjk) (Functor.map_zero F _ _)))
  (Eq.trans (Eq.symm (Functor.map_comp F k i))
    (Eq.trans (congrArg (Functor.map F) hki) (Functor.map_zero F _ _)))

/-- For an exact additive F between abelian categories, cyclic maps
i : X ⟶ X, j : X ⟶ Y and k : Y ⟶ X with zero consecutive composites
have this compression comparison through the preserved cokernel and kernel. -/
def mapFunctorIso : (S).map F ≅ SF :=
  ShortComplex.isoMk (PreservesCokernel.iso F i) (Iso.refl (F.obj Y))
    (PreservesKernel.iso F i) (by
      apply (cancel_epi (F.map (cokernel.π i))).1
      have hmap : F.map (cokernel.π i) ≫ F.map ((S).f) = F.map j :=
        (F.map_comp (cokernel.π i) ((S).f)).symm.trans
          (congrArg (Functor.map F) (π_comp_f i j k hij hjk hki))
      have hleft : F.map (cokernel.π i) ≫
          ((PreservesCokernel.iso F i).hom ≫ (SF).f) = F.map j := by
        rw [PreservesCokernel.π_iso_hom_assoc, π_comp_f]
      have hright : F.map (cokernel.π i) ≫
          (((S).map F).f ≫ (Iso.refl (F.obj Y)).hom) = F.map j := by
        let f : F.obj (cokernel i) ⟶ F.obj Y := F.map ((S).f)
        change F.map (cokernel.π i) ≫ (f ≫ 𝟙 (F.obj Y)) = F.map j
        exact Eq.trans
          (congrArg (fun g : F.obj (cokernel i) ⟶ F.obj Y =>
            F.map (cokernel.π i) ≫ g) (Category.comp_id f)) hmap
      exact hleft.trans hright.symm) (by
      apply (cancel_mono (kernel.ι (F.map i))).1
      have hmap : F.map ((S).g) ≫ F.map (kernel.ι i) = F.map k :=
        (F.map_comp ((S).g) (kernel.ι i)).symm.trans
          (congrArg (Functor.map F) (g_comp_ι i j k hij hjk hki))
      have hleft : ((Iso.refl (F.obj Y)).hom ≫ (SF).g) ≫ kernel.ι (F.map i) = F.map k := by
        rw [Iso.refl_hom, Category.id_comp, g_comp_ι]
      have hright : (((S).map F).g ≫ (PreservesKernel.iso F i).hom) ≫
          kernel.ι (F.map i) = F.map k := by
        simpa only [ShortComplex.map_g, Category.assoc, PreservesKernel.iso_hom,
          kernelComparison_comp_ι] using hmap
      exact hleft.trans hright.symm)

private theorem mapFunctorIso_hom_τ₁ :
    (mapFunctorIso F i j k hij hjk hki).hom.τ₁ = (PreservesCokernel.iso F i).hom := by
  simp only [mapFunctorIso, ShortComplex.isoMk_hom_τ₁]

private theorem mapFunctorIso_hom_τ₃ :
    (mapFunctorIso F i j k hij hjk hki).hom.τ₃ = (PreservesKernel.iso F i).hom := by
  simp only [mapFunctorIso, ShortComplex.isoMk_hom_τ₃]

/-- The middle component of the compression comparison is the identity of F.obj Y. -/
theorem mapFunctorIso_middle :
    (mapFunctorIso F i j k hij hjk hki).hom.τ₂ = 𝟙 (F.obj Y) := by
  simp only [mapFunctorIso, ShortComplex.isoMk_hom_τ₂, Iso.refl_hom]

/-- The left component retains F of the original cokernel projection. -/
@[reassoc]
theorem mapFunctorIso_π :
    F.map (cokernel.π i) ≫ (mapFunctorIso F i j k hij hjk hki).hom.τ₁ =
      cokernel.π (F.map i) := by
  rw [mapFunctorIso_hom_τ₁, PreservesCokernel.π_iso_hom]

/-- The right component retains F of the original kernel inclusion. -/
@[reassoc]
theorem mapFunctorIso_ι :
    (mapFunctorIso F i j k hij hjk hki).hom.τ₃ ≫ kernel.ι (F.map i) =
      F.map (kernel.ι i) := by
  rw [mapFunctorIso_hom_τ₃, PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {X' Y' : C} (i' : X' ⟶ X') (j' : X' ⟶ Y') (k' : Y' ⟶ X')
  (hij' : i' ≫ j' = 0) (hjk' : j' ≫ k' = 0) (hki' : k' ≫ i' = 0)
  (α : X ⟶ X') (β : Y ⟶ Y')
  (hi : i ≫ α = α ≫ i') (hj : j ≫ β = α ≫ j') (hk : k ≫ α = β ≫ k')

local notation "SF'" => compressed (Functor.map F i') (Functor.map F j') (Functor.map F k')
  (Eq.trans (Eq.symm (Functor.map_comp F i' j'))
    (Eq.trans (congrArg (Functor.map F) hij') (Functor.map_zero F _ _)))
  (Eq.trans (Eq.symm (Functor.map_comp F j' k'))
    (Eq.trans (congrArg (Functor.map F) hjk') (Functor.map_zero F _ _)))
  (Eq.trans (Eq.symm (Functor.map_comp F k' i'))
    (Eq.trans (congrArg (Functor.map F) hki') (Functor.map_zero F _ _)))

/-- Maps α : X ⟶ X' and β : Y ⟶ Y' respecting i, j and k give the
coefficient-image compressed map, with middle component F.map β. -/
def mapFunctorMap : SF ⟶ SF' :=
  map (F.map i) (F.map j) (F.map k)
    (by rw [← F.map_comp, hij, F.map_zero])
    (by rw [← F.map_comp, hjk, F.map_zero])
    (by rw [← F.map_comp, hki, F.map_zero])
    (F.map i') (F.map j') (F.map k')
    (by rw [← F.map_comp, hij', F.map_zero])
    (by rw [← F.map_comp, hjk', F.map_zero])
    (by rw [← F.map_comp, hki', F.map_zero])
    (F.map α) (F.map β)
    (by rw [← F.map_comp, hi, F.map_comp])
    (by rw [← F.map_comp, hj, F.map_comp])
    (by rw [← F.map_comp, hk, F.map_comp])

/-- The preserved kernel and cokernel charts commute with the compressed
map of the original cyclic data under F. -/
theorem mapFunctorIso_naturality :
    F.mapShortComplex.map (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk) ≫
        (mapFunctorIso F i' j' k' hij' hjk' hki').hom =
      (mapFunctorIso F i j k hij hjk hki).hom ≫
        mapFunctorMap F i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk := by
  apply Hom.ext
  · simp only [ShortComplex.comp_τ₁, Functor.mapShortComplex_map_τ₁,
      mapFunctorIso_hom_τ₁]
    exact (preserves_cokernel_iso_comp_cokernel_map (f := i) (G := F) i' α α hi).symm
  · simp only [ShortComplex.comp_τ₂, Functor.mapShortComplex_map_τ₂, mapFunctorIso_middle]
    change F.map β ≫ 𝟙 (F.obj Y') = 𝟙 (F.obj Y) ≫ F.map β
    exact (Category.comp_id (F.map β)).trans (Category.id_comp (F.map β)).symm
  · simp only [ShortComplex.comp_τ₃, Functor.mapShortComplex_map_τ₃,
      mapFunctorIso_hom_τ₃, PreservesKernel.iso_hom]
    exact (kernelComparison_comp_kernel_map (f := i) (G := F) i' α α hi).symm

/-- If the original pairs (i,j), (j,k) and (k,i) are exact, an exact
additive F takes their cyclic data to a short exact mapped compression. -/
theorem shortExact_mapped
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact) : (SF).ShortExact :=
  ShortComplex.shortExact_of_iso (mapFunctorIso F i j k hij hjk hki)
    ((shortExact i j k hij hjk hki h₁ h₂ h₃).map_of_exact F)

end CategoryTheory.ShortComplex.CyclicCompression
