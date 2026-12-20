/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Composition and target naturality of kernel comparisons

Kernel and cokernel comparison maps compose with coefficient functors in
their native order. A natural transformation of zero-preserving functors
gives the corresponding comparison square. The formulas require only the
displayed kernels and cokernels; preservation of these limits is not assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD vE uE

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  {X Y : C} (f : X ⟶ Y)
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

section Kernels

variable [HasKernel f] [HasKernel (F.map f)]

/-- Applying two coefficient functors factors the kernel comparison through the first comparison. -/
theorem kernelComparison_comp_functors (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [HasKernel (G.map (F.map f))] :
    kernelComparison f (F ⋙ G) =
      G.map (kernelComparison f F) ≫ kernelComparison (F.map f) G := by
  apply (cancel_mono (kernel.ι (G.map (F.map f)))).1
  rw [kernelComparison_comp_ι, Category.assoc, kernelComparison_comp_ι,
    ← G.map_comp, kernelComparison_comp_ι]

/-- A natural transformation of coefficient functors intertwines their kernel comparisons. -/
theorem kernelComparison_target_naturality (F' : C ⥤ D) [F'.PreservesZeroMorphisms]
    [HasKernel (F'.map f)] (η : F ⟶ F') :
    η.app (kernel f) ≫ kernelComparison f F' =
      kernelComparison f F ≫ kernel.map (F.map f) (F'.map f)
        (η.app X) (η.app Y) (η.naturality f) := by
  apply (cancel_mono (kernel.ι (F'.map f))).1
  rw [Category.assoc, kernelComparison_comp_ι, Category.assoc, kernel.lift_ι,
    ← Category.assoc, kernelComparison_comp_ι]
  exact (η.naturality (kernel.ι f)).symm

end Kernels

section Cokernels

variable [HasCokernel f] [HasCokernel (F.map f)]

/-- Cokernel comparisons compose with coefficient functors
in the corresponding opposite direction. -/
theorem cokernelComparison_comp_functors (G : D ⥤ E) [G.PreservesZeroMorphisms]
    [HasCokernel (G.map (F.map f))] :
    cokernelComparison f (F ⋙ G) =
      cokernelComparison (F.map f) G ≫ G.map (cokernelComparison f F) := by
  apply (cancel_epi (cokernel.π (G.map (F.map f)))).1
  rw [π_comp_cokernelComparison, ← Category.assoc, π_comp_cokernelComparison,
    ← G.map_comp, π_comp_cokernelComparison]

/-- A coefficient natural transformation gives the cokernel comparison square. -/
theorem cokernelComparison_target_naturality (F' : C ⥤ D) [F'.PreservesZeroMorphisms]
    [HasCokernel (F'.map f)] (η : F ⟶ F') :
    cokernel.map (F.map f) (F'.map f) (η.app X) (η.app Y) (η.naturality f) ≫
        cokernelComparison f F' =
      cokernelComparison f F ≫ η.app (cokernel f) := by
  have hm : cokernel.π (F.map f) ≫
      cokernel.map (F.map f) (F'.map f) (η.app X) (η.app Y) (η.naturality f) =
      η.app Y ≫ cokernel.π (F'.map f) := by
    simp only [cokernel.map, cokernel.π_desc]
  apply (cancel_epi (cokernel.π (F.map f))).1
  rw [← Category.assoc, hm, Category.assoc, π_comp_cokernelComparison,
    ← Category.assoc, π_comp_cokernelComparison]
  exact (η.naturality (cokernel.π f)).symm

end Cokernels

omit F [F.PreservesZeroMorphisms] in
/-- The identity coefficient functor has the identity kernel comparison. -/
theorem kernelComparison_id_functor [HasKernel f] : kernelComparison f (𝟭 C) = 𝟙 _ := by
  apply (cancel_mono (kernel.ι f)).1
  simp only [kernelComparison_comp_ι, Functor.id_map, Category.id_comp]

omit F [F.PreservesZeroMorphisms] in
/-- The identity coefficient functor has the identity cokernel comparison. -/
theorem cokernelComparison_id_functor [HasCokernel f] :
    cokernelComparison f (𝟭 C) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π f)).1
  simp only [π_comp_cokernelComparison, Functor.id_map, Category.comp_id]

end CategoryTheory.Limits
