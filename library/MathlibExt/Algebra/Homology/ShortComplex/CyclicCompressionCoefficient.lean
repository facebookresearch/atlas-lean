/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompressionExactFunctor

/-!
# Coefficient naturality of cyclic compression comparisons

Let F and G be exact additive functors between abelian categories and let
α : F ⟶ G be any natural transformation. Its components on the two original
objects give a map between the compressions of the coefficient images of
i : X ⟶ X, j : X ⟶ Y and k : Y ⟶ X.

The preserved-kernel and preserved-cokernel chart equations identify this map
with the original coefficient transformation through the compression
comparisons. Identity and composition of coefficient transformations retain
the same canonical cyclic maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.CyclicCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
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
local notation "SG" => compressed (Functor.map G i) (Functor.map G j) (Functor.map G k)
  (Eq.trans (Eq.symm (Functor.map_comp G i j))
    (Eq.trans (congrArg (Functor.map G) hij) (Functor.map_zero G _ _)))
  (Eq.trans (Eq.symm (Functor.map_comp G j k))
    (Eq.trans (congrArg (Functor.map G) hjk) (Functor.map_zero G _ _)))
  (Eq.trans (Eq.symm (Functor.map_comp G k i))
    (Eq.trans (congrArg (Functor.map G) hki) (Functor.map_zero G _ _)))

/-- The actual components of α on X and Y respect the three original cyclic
maps and therefore induce a map between the coefficient-image compressions. -/
def coefficientMap (α : F ⟶ G) : SF ⟶ SG :=
  map (F.map i) (F.map j) (F.map k)
    (by rw [← F.map_comp, hij, F.map_zero])
    (by rw [← F.map_comp, hjk, F.map_zero])
    (by rw [← F.map_comp, hki, F.map_zero])
    (G.map i) (G.map j) (G.map k)
    (by rw [← G.map_comp, hij, G.map_zero])
    (by rw [← G.map_comp, hjk, G.map_zero])
    (by rw [← G.map_comp, hki, G.map_zero])
    (α.app X) (α.app Y) (α.naturality i) (α.naturality j) (α.naturality k)

/-- The original cokernel projection detects the coefficient component on X. -/
@[reassoc]
theorem coefficientMap_π (α : F ⟶ G) :
    cokernel.π (F.map i) ≫ (coefficientMap F G i j k hij hjk hki α).τ₁ =
      α.app X ≫ cokernel.π (G.map i) :=
  cokernel.π_desc _ _ _

/-- The original kernel inclusion detects that same coefficient component on X. -/
@[reassoc]
theorem coefficientMap_ι (α : F ⟶ G) :
    (coefficientMap F G i j k hij hjk hki α).τ₃ ≫ kernel.ι (G.map i) =
      kernel.ι (F.map i) ≫ α.app X :=
  kernel.lift_ι _ _ _

/-- The middle comparison is the actual coefficient component on Y. -/
theorem coefficientMap_middle (α : F ⟶ G) :
    (coefficientMap F G i j k hij hjk hki α).τ₂ = α.app Y := rfl

/-- An arbitrary exact-functor coefficient transformation commutes with the
canonical compression comparisons; the square is derived from its components. -/
theorem comparison_coefficient_square (α : F ⟶ G) :
    (S).mapNatTrans α ≫ (mapFunctorIso G i j k hij hjk hki).hom =
      (mapFunctorIso F i j k hij hjk hki).hom ≫
        coefficientMap F G i j k hij hjk hki α := by
  apply Hom.ext
  · change α.app (cokernel i) ≫ (PreservesCokernel.iso G i).hom =
      (PreservesCokernel.iso F i).hom ≫ (coefficientMap F G i j k hij hjk hki α).τ₁
    apply (cancel_epi (F.map (cokernel.π i))).1
    have hleft : F.map (cokernel.π i) ≫
        (α.app (cokernel i) ≫ (PreservesCokernel.iso G i).hom) =
        α.app X ≫ cokernel.π (G.map i) := by
      rw [← Category.assoc, α.naturality (cokernel.π i), Category.assoc,
        PreservesCokernel.π_iso_hom]
    have hright : F.map (cokernel.π i) ≫
        ((PreservesCokernel.iso F i).hom ≫ (coefficientMap F G i j k hij hjk hki α).τ₁) =
        α.app X ≫ cokernel.π (G.map i) := by
      rw [← Category.assoc, PreservesCokernel.π_iso_hom, coefficientMap_π]
    exact hleft.trans hright.symm
  · change α.app Y ≫ 𝟙 (G.obj Y) = 𝟙 (F.obj Y) ≫ α.app Y
    simp only [Category.comp_id, Category.id_comp]
  · change α.app (kernel i) ≫ (PreservesKernel.iso G i).hom =
      (PreservesKernel.iso F i).hom ≫ (coefficientMap F G i j k hij hjk hki α).τ₃
    apply (cancel_mono (kernel.ι (G.map i))).1
    have hleft : (α.app (kernel i) ≫ (PreservesKernel.iso G i).hom) ≫
        kernel.ι (G.map i) = F.map (kernel.ι i) ≫ α.app X := by
      rw [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]
      exact (α.naturality (kernel.ι i)).symm
    have hright : ((PreservesKernel.iso F i).hom ≫
        (coefficientMap F G i j k hij hjk hki α).τ₃) ≫
        kernel.ι (G.map i) = F.map (kernel.ι i) ≫ α.app X := by
      rw [Category.assoc, coefficientMap_ι, ← Category.assoc, PreservesKernel.iso_hom,
        kernelComparison_comp_ι]
    exact hleft.trans hright.symm

/-- The identity coefficient transformation gives the identity compressed map. -/
@[simp]
theorem coefficientMap_id :
    coefficientMap F F i j k hij hjk hki (𝟙 F) = 𝟙 SF := by
  simp only [coefficientMap, NatTrans.id_app, map_id]

variable (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Composition of actual coefficient transformations composes the same
native compressed maps, with the original projection and inclusion equations. -/
theorem coefficientMap_comp (α : F ⟶ G) (β : G ⟶ H) :
    coefficientMap F G i j k hij hjk hki α ≫ coefficientMap G H i j k hij hjk hki β =
      coefficientMap F H i j k hij hjk hki (α ≫ β) := by
  apply Hom.ext
  · apply (cancel_epi (cokernel.π (F.map i))).1
    simp only [ShortComplex.comp_τ₁, Category.assoc, coefficientMap_π,
      coefficientMap_π_assoc, NatTrans.comp_app]
  · rfl
  · apply (cancel_mono (kernel.ι (H.map i))).1
    simp only [ShortComplex.comp_τ₃, Category.assoc, coefficientMap_ι,
      coefficientMap_ι_assoc, NatTrans.comp_app]

end CategoryTheory.ShortComplex.CyclicCompression
