/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefect
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonNaturality

/-!
# Coefficient transformations act on comparison defects

An arbitrary transformation of additive coefficient functors gives the existing
comparison square. The native maps of its kernel and cokernel transport both
defects. Their inclusion and projection characteristics retain the original
coefficient component and the homology map of the actual mapped transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive] (S : ShortComplex C)
  [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair S.toCycles 0) G]

/-- The actual coefficient square induces a map on classes lost by comparison. -/
def coefficientKernel (τ : F ⟶ G) : kernelObj F S ⟶ kernelObj G S :=
  kernel.map (homologyCokernelComparison S F) (homologyCokernelComparison S G)
    (τ.app S.homology) (homologyMap (S.mapNatTrans τ))
    (homologyCokernelComparison_coefficient_naturality S F G τ)

/-- The same actual coefficient square induces a map on the cokernel defect. -/
def coefficientCokernel (τ : F ⟶ G) : cokernelObj F S ⟶ cokernelObj G S :=
  cokernel.map (homologyCokernelComparison S F) (homologyCokernelComparison S G)
    (τ.app S.homology) (homologyMap (S.mapNatTrans τ))
    (homologyCokernelComparison_coefficient_naturality S F G τ)

/-- Coefficient transport on the kernel retains the original homology component. -/
@[reassoc (attr := simp)]
lemma coefficientKernel_ι (τ : F ⟶ G) :
    coefficientKernel F G S τ ≫ kernel.ι (homologyCokernelComparison S G) =
      kernel.ι (homologyCokernelComparison S F) ≫ τ.app S.homology := by
  dsimp only [coefficientKernel, kernel.map]
  rw [kernel.lift_ι]

/-- Coefficient transport on the cokernel retains the mapped-row homology map. -/
@[reassoc (attr := simp)]
lemma π_coefficientCokernel (τ : F ⟶ G) :
    cokernel.π (homologyCokernelComparison S F) ≫ coefficientCokernel F G S τ =
      homologyMap (S.mapNatTrans τ) ≫ cokernel.π (homologyCokernelComparison S G) := by
  dsimp only [coefficientCokernel, cokernel.map]
  rw [cokernel.π_desc]

/-- A zero coefficient transformation induces a zero kernel-defect map. -/
@[simp]
lemma coefficientKernel_zero : coefficientKernel F G S 0 = 0 := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S G))).1
  rw [coefficientKernel_ι]
  change kernel.ι (homologyCokernelComparison S F) ≫ (0 : F.obj S.homology ⟶ G.obj S.homology) =
    (0 : kernelObj F S ⟶ kernelObj G S) ≫ kernel.ι (homologyCokernelComparison S G)
  simp only [comp_zero, zero_comp]

/-- A zero coefficient transformation induces a zero cokernel-defect map. -/
@[simp]
lemma coefficientCokernel_zero : coefficientCokernel F G S 0 = 0 := by
  have hz : S.mapNatTrans (0 : F ⟶ G) = 0 := by
    apply ShortComplex.hom_ext <;> rfl
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [π_coefficientCokernel, hz, homologyMap_zero, comp_zero, zero_comp]

/-- The identity coefficient transformation is the identity on the kernel defect. -/
@[simp]
lemma coefficientKernel_id : coefficientKernel F F S (𝟙 F) = 𝟙 (kernelObj F S) := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S F))).1
  rw [coefficientKernel_ι]
  change kernel.ι (homologyCokernelComparison S F) ≫ 𝟙 (F.obj S.homology) =
    𝟙 (kernelObj F S) ≫ kernel.ι (homologyCokernelComparison S F)
  simp only [Category.comp_id, Category.id_comp]

/-- The identity coefficient transformation is the identity on the cokernel defect. -/
@[simp]
lemma coefficientCokernel_id : coefficientCokernel F F S (𝟙 F) = 𝟙 (cokernelObj F S) := by
  have hid : S.mapNatTrans (𝟙 F) = 𝟙 (S.map F) := by
    apply ShortComplex.hom_ext <;> rfl
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [π_coefficientCokernel, hid, homologyMap_id, Category.comp_id, Category.id_comp]

variable (H : C ⥤ D) [H.Additive]
  [PreservesColimit (parallelPair S.toCycles 0) H]

/-- Composed coefficient transformations act in the same order on kernel defects. -/
@[reassoc]
lemma coefficientKernel_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    coefficientKernel F H S (τ ≫ σ) =
      coefficientKernel F G S τ ≫ coefficientKernel G H S σ := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S H))).1
  simp only [Category.assoc, coefficientKernel_ι, coefficientKernel_ι_assoc, NatTrans.comp_app]

/-- Composed coefficient transformations act in the same order on cokernel defects. -/
@[reassoc]
lemma coefficientCokernel_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    coefficientCokernel F H S (τ ≫ σ) =
      coefficientCokernel F G S τ ≫ coefficientCokernel G H S σ := by
  have hs : S.mapNatTrans (τ ≫ σ) = S.mapNatTrans τ ≫ S.mapNatTrans σ := by
    apply ShortComplex.hom_ext <;> rfl
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [Category.assoc, π_coefficientCokernel, π_coefficientCokernel_assoc,
    hs, homologyMap_comp]

end CategoryTheory.ShortComplex.HomologyComparisonDefect
