/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderTargetTransport
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernel and cokernel witnesses of transported cochain readers

For an exact additive target functor, the canonical transport of an
cochain-to-derived reader has kernel and cokernel isomorphic to
the mapped original kernel and cokernel. The comparisons combine
the endpoint isomorphisms with preservation of kernels and cokernels.
Their characteristics retain the original inclusions
and quotient projections.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} (c : ComplexShape I) (i : I)
  (F : C ⥤ D) [F.Additive]
  (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (K : HomologicalComplex C c) (n : ℕ) (X : C)
  (r : ((F.mapHomologicalComplex c).obj K).homology i ⟶ (F.rightDerived n).obj X)

/-- The reader arrow is compared to the actual mapped original arrow. -/
def cochainDerivedReaderTargetArrowIso :
    Arrow.mk (cochainDerivedReaderTargetTransport c i F U K n X r) ≅ Arrow.mk (U.map r) :=
  Arrow.isoMk
    ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
      ((F.mapHomologicalComplex c).obj K))
    ((F.rightDerivedCompIso U n).app X)
    (cochainDerivedReaderTargetTransport_comparison c i F U K n X r).symm

/-- The transported reader kernel is the mapped original reader kernel. -/
def cochainDerivedReaderTargetKernelIso :
    kernel (cochainDerivedReaderTargetTransport c i F U K n X r) ≅ U.obj (kernel r) :=
  kernel.mapIso _ _
    ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
      ((F.mapHomologicalComplex c).obj K))
    ((F.rightDerivedCompIso U n).app X)
    (cochainDerivedReaderTargetTransport_comparison c i F U K n X r) ≪≫
      (PreservesKernel.iso U r).symm

/-- The transported reader cokernel is the mapped original reader cokernel. -/
def cochainDerivedReaderTargetCokernelIso :
    cokernel (cochainDerivedReaderTargetTransport c i F U K n X r) ≅ U.obj (cokernel r) :=
  cokernel.mapIso _ _
    ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
      ((F.mapHomologicalComplex c).obj K))
    ((F.rightDerivedCompIso U n).app X)
    (cochainDerivedReaderTargetTransport_comparison c i F U K n X r) ≪≫
      (PreservesCokernel.iso U r).symm

/-- The original kernel inclusion is retained through both native comparisons. -/
@[reassoc]
theorem cochainDerivedReaderTargetKernelIso_hom_ι :
    (cochainDerivedReaderTargetKernelIso c i F U K n X r).hom ≫
        U.map (kernel.ι r) =
      kernel.ι (cochainDerivedReaderTargetTransport c i F U K n X r) ≫
        ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
          ((F.mapHomologicalComplex c).obj K)).hom := by
  simp only [cochainDerivedReaderTargetKernelIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, PreservesKernel.iso_inv_ι, kernel.mapIso_hom, kernel.map, kernel.lift_ι]

/-- The original cokernel projection is retained through both native comparisons. -/
@[reassoc]
theorem cochainDerivedReaderTargetCokernelIso_π_hom :
    cokernel.π (cochainDerivedReaderTargetTransport c i F U K n X r) ≫
        (cochainDerivedReaderTargetCokernelIso c i F U K n X r).hom =
      (F.rightDerivedCompIso U n).hom.app X ≫ U.map (cokernel.π r) := by
  simp only [cochainDerivedReaderTargetCokernelIso, Iso.trans_hom, Iso.symm_hom,
    cokernel.mapIso_hom]
  rw [← Category.assoc, cokernel.map, cokernel.π_desc, Category.assoc,
    PreservesCokernel.iso_inv, π_comp_cokernelComparison]

/-- The inverse kernel characteristic retains the original transported inclusion. -/
@[reassoc]
theorem cochainDerivedReaderTargetKernelIso_inv_ι :
    (cochainDerivedReaderTargetKernelIso c i F U K n X r).inv ≫
        kernel.ι (cochainDerivedReaderTargetTransport c i F U K n X r) =
      U.map (kernel.ι r) ≫
        ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
          ((F.mapHomologicalComplex c).obj K)).inv := by
  let b := (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
    ((F.mapHomologicalComplex c).obj K)
  apply (cancel_mono b.hom).mp
  rw [Category.assoc, ← cochainDerivedReaderTargetKernelIso_hom_ι,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse cokernel characteristic retains the original transported projection. -/
@[reassoc]
theorem cochainDerivedReaderTargetCokernelIso_π_inv :
    U.map (cokernel.π r) ≫
        (cochainDerivedReaderTargetCokernelIso c i F U K n X r).inv =
      (F.rightDerivedCompIso U n).inv.app X ≫
        cokernel.π (cochainDerivedReaderTargetTransport c i F U K n X r) := by
  let a := (F.rightDerivedCompIso U n).app X
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc, ← cochainDerivedReaderTargetCokernelIso_π_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Native kernel-zero detection agrees for the two actual reader kernels. -/
theorem cochainDerivedReaderTargetKernel_isZero_iff :
    IsZero (kernel (cochainDerivedReaderTargetTransport c i F U K n X r)) ↔
      IsZero (U.obj (kernel r)) :=
  (cochainDerivedReaderTargetKernelIso c i F U K n X r).isZero_iff

/-- Native cokernel-zero detection agrees for the two actual reader cokernels. -/
theorem cochainDerivedReaderTargetCokernel_isZero_iff :
    IsZero (cokernel (cochainDerivedReaderTargetTransport c i F U K n X r)) ↔
      IsZero (U.obj (cokernel r)) :=
  (cochainDerivedReaderTargetCokernelIso c i F U K n X r).isZero_iff

end CategoryTheory.Functor
