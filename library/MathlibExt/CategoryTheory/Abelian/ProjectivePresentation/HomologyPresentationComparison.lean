/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.KernelRow
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.KernelComparisonHomology

/-!
# The actual general homology comparison of a projective presentation

The zero-incoming complex of the original presentation epimorphism has
homology equal to its native kernel through constructed charts. The general
homology comparison is the original native kernel comparison in these
charts. Right exactness therefore makes it epic. Monicity of the actual
mapped kernel inclusion earns an inverse; no expected comparison iso is
supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectivePresentation X)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- The actual presentation homology comparison is the native kernel comparison in its charts. -/
lemma homologyComparison_presentation_kernel_characteristic :
    F.map (ShortComplex.homologyKernelIsoOfZeroF
        (ShortComplex.zeroIncomingComplex P.f) rfl).inv ≫
      ShortComplex.homologyCokernelComparison (ShortComplex.zeroIncomingComplex P.f) F ≫
        (ShortComplex.zeroIncomingMappedHomologyKernelIso P.f F).hom = kernelComparison P.f F :=
  ShortComplex.kernelComparison_eq_transported_homologyCokernelComparison P.f F

/-- Right exactness makes the actual original presentation homology comparison epic. -/
lemma homologyComparison_presentation_epi :
    Epi (ShortComplex.homologyCokernelComparison (ShortComplex.zeroIncomingComplex P.f) F) := by
  let a := F.map (ShortComplex.homologyKernelIsoOfZeroF
    (ShortComplex.zeroIncomingComplex P.f) rfl).inv
  let b := (ShortComplex.zeroIncomingMappedHomologyKernelIso P.f F).hom
  have h : Epi (a ≫ ShortComplex.homologyCokernelComparison
      (ShortComplex.zeroIncomingComplex P.f) F ≫ b) := by
    rw [homologyComparison_presentation_kernel_characteristic P F]
    exact kernelComparison_epi P F
  have h' : Epi (a ≫ ShortComplex.homologyCokernelComparison
      (ShortComplex.zeroIncomingComplex P.f) F) :=
    (epi_comp_iff_of_isIso _ b).1 (by simpa only [Category.assoc] using h)
  letI := h'
  exact epi_of_epi_fac (rfl : a ≫ ShortComplex.homologyCokernelComparison
    (ShortComplex.zeroIncomingComplex P.f) F = a ≫ ShortComplex.homologyCokernelComparison
      (ShortComplex.zeroIncomingComplex P.f) F)

variable (hmono : Mono (F.map (kernel.ι P.f)))

/-- The actual mapped-kernel monicity condition earns a native presentation comparison iso. -/
def presentationKernelComparisonIso : F.obj (kernel P.f) ≅ kernel (F.map P.f) := by
  letI := (kernelComparison_isIso_iff_mapped_inclusion_mono P F).2 hmono
  exact asIso (kernelComparison P.f F)

/-- Actual kernel and homology charts transport the earned native iso to presentation homology. -/
def presentationHomologyComparisonIso :
    F.obj (ShortComplex.zeroIncomingComplex P.f).homology ≅
      ((ShortComplex.zeroIncomingComplex P.f).map F).homology :=
  F.mapIso (ShortComplex.homologyKernelIsoOfZeroF (ShortComplex.zeroIncomingComplex P.f) rfl) ≪≫
    presentationKernelComparisonIso P F hmono ≪≫
      (ShortComplex.zeroIncomingMappedHomologyKernelIso P.f F).symm

/-- The earned presentation homology iso retains the original general comparison homomorphism. -/
lemma presentationHomologyComparisonIso_hom :
    (presentationHomologyComparisonIso P F hmono).hom =
      ShortComplex.homologyCokernelComparison (ShortComplex.zeroIncomingComplex P.f) F := by
  apply (cancel_epi (F.map (ShortComplex.homologyKernelIsoOfZeroF
    (ShortComplex.zeroIncomingComplex P.f) rfl).inv)).mp
  apply (cancel_mono (ShortComplex.zeroIncomingMappedHomologyKernelIso P.f F).hom).mp
  simp only [presentationHomologyComparisonIso, Iso.trans_hom, Functor.mapIso_hom,
    presentationKernelComparisonIso, asIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id,
    homologyComparison_presentation_kernel_characteristic]

include hmono in
/-- Mapped-kernel monicity consequently earns invertibility of the actual general comparison. -/
lemma homologyComparison_presentation_isIso :
    IsIso (ShortComplex.homologyCokernelComparison (ShortComplex.zeroIncomingComplex P.f) F) := by
  rw [← presentationHomologyComparisonIso_hom P F hmono]
  infer_instance

end CategoryTheory.ProjectivePresentation
