/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.TargetTransportMixedNaturality
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Kernels and cokernels of mixed derived coefficient maps

The canonical target comparisons identify the arrow of a mixed derived
coefficient map with its original mixed postcomposition map. Applying the
native kernel and cokernel comparisons gives isomorphisms of functors,
with characteristic equations for their original inclusions and projections.
The coefficient transformations need not be monic, epic or invertible.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F F' : C ⥤ D) [F.Additive] [F'.Additive]
  (U V : D ⥤ E) [U.Additive] [V.Additive]
  [U.PreservesHomology] [V.PreservesHomology]
  (α : F ⟶ F') (τ : U ⟶ V) (n : ℕ)

/-- The two original coefficient arrows are compared by the canonical endpoint Isos. -/
def rightDerivedMixedCoefficientArrowIso :
    Arrow.mk (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ≅
      Arrow.mk (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) :=
  Arrow.isoMk (F.rightDerivedCompIso U n) (F'.rightDerivedCompIso V n)
    (rightDerivedCompIso_hom_naturality_mixed F F' U V α τ n).symm

/-- Native kernels of the two mixed maps are naturally isomorphic. -/
def rightDerivedMixedCoefficientKernelIso :
    Limits.kernel (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ≅
      Limits.kernel (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) :=
  kernel.mapIso _ _ (F.rightDerivedCompIso U n) (F'.rightDerivedCompIso V n)
    (rightDerivedCompIso_hom_naturality_mixed F F' U V α τ n)

/-- Native cokernels of the two mixed maps are naturally isomorphic. -/
def rightDerivedMixedCoefficientCokernelIso :
    cokernel (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ≅
      cokernel (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) :=
  cokernel.mapIso _ _ (F.rightDerivedCompIso U n) (F'.rightDerivedCompIso V n)
    (rightDerivedCompIso_hom_naturality_mixed F F' U V α τ n)

/-- The kernel comparison preserves the original derived inclusion. -/
@[reassoc]
theorem rightDerivedMixedCoefficientKernelIso_hom_ι :
    (rightDerivedMixedCoefficientKernelIso F F' U V α τ n).hom ≫
        kernel.ι (whiskerRight (NatTrans.rightDerived α n) U ≫
          whiskerLeft (F'.rightDerived n) τ) =
      kernel.ι (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ≫
        (F.rightDerivedCompIso U n).hom := by
  simp only [rightDerivedMixedCoefficientKernelIso, kernel.mapIso_hom,
    kernel.map, kernel.lift_ι]

/-- The inverse kernel comparison preserves the postcomposition inclusion. -/
@[reassoc]
theorem rightDerivedMixedCoefficientKernelIso_inv_ι :
    (rightDerivedMixedCoefficientKernelIso F F' U V α τ n).inv ≫
        kernel.ι (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) =
      kernel.ι (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) ≫ (F.rightDerivedCompIso U n).inv := by
  apply (cancel_mono (F.rightDerivedCompIso U n).hom).mp
  rw [Category.assoc, ← rightDerivedMixedCoefficientKernelIso_hom_ι,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The cokernel comparison preserves the original derived projection. -/
@[reassoc]
theorem rightDerivedMixedCoefficientCokernelIso_π_hom :
    cokernel.π (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ≫
        (rightDerivedMixedCoefficientCokernelIso F F' U V α τ n).hom =
      (F'.rightDerivedCompIso V n).hom ≫
        cokernel.π (whiskerRight (NatTrans.rightDerived α n) U ≫
          whiskerLeft (F'.rightDerived n) τ) := by
  simp only [rightDerivedMixedCoefficientCokernelIso, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc]

/-- The inverse cokernel comparison preserves the postcomposition projection. -/
@[reassoc]
theorem rightDerivedMixedCoefficientCokernelIso_π_inv :
    cokernel.π (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) ≫
        (rightDerivedMixedCoefficientCokernelIso F F' U V α τ n).inv =
      (F'.rightDerivedCompIso V n).inv ≫
        cokernel.π (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) := by
  apply (cancel_epi (F'.rightDerivedCompIso V n).hom).mp
  rw [← Category.assoc, ← rightDerivedMixedCoefficientCokernelIso_π_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- Monicity of the mixed map is equivalent to its actual transported monicity. -/
theorem mono_rightDerived_mixed_iff :
    Mono (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ↔
      Mono (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) :=
  (MorphismProperty.monomorphisms (C ⥤ E)).arrow_mk_iso_iff
    (rightDerivedMixedCoefficientArrowIso F F' U V α τ n)

/-- Epimorphy of the mixed map is equivalent to its actual transported epimorphy. -/
theorem epi_rightDerived_mixed_iff :
    Epi (NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n) ↔
      Epi (whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ) :=
  (MorphismProperty.epimorphisms (C ⥤ E)).arrow_mk_iso_iff
    (rightDerivedMixedCoefficientArrowIso F F' U V α τ n)

end CategoryTheory.Functor
