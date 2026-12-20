/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryTransport

/-!
# The two homology objects of a transported four-term boundary

The kernel of the transported boundary is the homology at the first interior mapped term.
Its cokernel is the homology at the second interior mapped term. Both charts are constructed
from the native opcycles/cycles charts and kernel/cokernel universal properties. The
coefficient functor is additive; preservation of kernels or cokernels is not assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact) (H : C ⥤ D) [H.Additive]

local notation "T₁" => (hS.sc' 0 1 2).map H
local notation "T₂" => (hS.sc' 1 2 3).map H
local notation "B" => hS.fourTermBoundaryTransport H
local notation "λ" => cokernel.desc T₁.f T₁.g T₁.zero
local notation "μ" => kernel.lift T₂.g T₂.f T₂.zero

/-- The first opcycles chart carries its outgoing map to the mapped cokernel descent. -/
@[reassoc]
theorem firstMappedOpcycles_fromOpcycles :
    T₁.fromOpcycles = T₁.opcyclesIsoCokernel.hom ≫ λ := by
  apply (cancel_epi T₁.pOpcycles).1
  simp only [Category.assoc, ShortComplex.opcyclesIsoCokernel_hom,
    ShortComplex.p_descOpcycles_assoc, cokernel.π_desc, ShortComplex.p_fromOpcycles]

/-- The second cycles chart carries its incoming map to the mapped kernel lift. -/
@[reassoc]
theorem secondMappedCycles_toCycles : T₂.toCycles ≫ T₂.cyclesIsoKernel.hom = μ := by
  apply (cancel_mono (kernel.ι T₂.g)).1
  simp only [Category.assoc, ShortComplex.cyclesIsoKernel_hom,
    kernel.lift_ι_assoc, kernel.lift_ι, ShortComplex.toCycles_i]

/-- The first mapped homology is the kernel of the actual transported boundary. -/
def firstMappedHomologyKernelIso : T₁.homology ≅ kernel B := by
  let e := T₁.opcyclesIsoCokernel
  have w : T₁.fromOpcycles ≫ (Iso.refl T₁.X₃).hom = e.hom ≫ λ := by
    rw [Iso.refl_hom, Category.comp_id]
    exact hS.firstMappedOpcycles_fromOpcycles H
  exact
    T₁.homologyIsKernel.conePointUniqueUpToIso (kernelIsKernel T₁.fromOpcycles) ≪≫
      kernel.mapIso T₁.fromOpcycles λ e (Iso.refl T₁.X₃) w ≪≫
        kernelIsoOfEq (hS.fourTermBoundaryTransport_desc H).symm ≪≫
          kernelCompMono B (kernel.ι T₂.g)

/-- The first error chart retains the native homology inclusion into opcycles. -/
@[reassoc]
theorem firstMappedHomologyKernelIso_hom_ι :
    (hS.firstMappedHomologyKernelIso H).hom ≫ kernel.ι B =
      T₁.homologyι ≫ T₁.opcyclesIsoCokernel.hom := by
  simp [firstMappedHomologyKernelIso, kernelCompMono, kernelIsoOfEq,
    kernel.mapIso, kernel.map, Category.assoc]

/-- The second mapped homology is the cokernel of the actual transported boundary. -/
def secondMappedHomologyCokernelIso : T₂.homology ≅ cokernel B := by
  let e := T₂.cyclesIsoKernel
  have w : T₂.toCycles ≫ e.hom = (Iso.refl T₂.X₁).hom ≫ μ := by
    rw [Iso.refl_hom, Category.id_comp]
    exact hS.secondMappedCycles_toCycles H
  exact
    T₂.homologyIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel T₂.toCycles) ≪≫
      cokernel.mapIso T₂.toCycles μ (Iso.refl T₂.X₁) e w ≪≫
        cokernelIsoOfEq (hS.fourTermBoundaryTransport_π H).symm ≪≫
          cokernelEpiComp (cokernel.π T₁.f) B

/-- The second error chart retains the native cycle quotient into homology. -/
@[reassoc]
theorem homologyπ_secondMappedHomologyCokernelIso_hom :
    T₂.homologyπ ≫ (hS.secondMappedHomologyCokernelIso H).hom =
      T₂.cyclesIsoKernel.hom ≫ cokernel.π B := by
  simp [secondMappedHomologyCokernelIso, cokernelEpiComp, cokernelIsoOfEq,
    cokernel.mapIso, cokernel.map, Category.assoc]

/-- The actual kernel error embeds in the mapped opcycles through the first homology chart. -/
@[reassoc]
theorem firstMappedHomologyKernelIso_inv_homologyι :
    (hS.firstMappedHomologyKernelIso H).inv ≫ T₁.homologyι =
      kernel.ι B ≫ T₁.opcyclesIsoCokernel.inv := by
  rw [← cancel_mono T₁.opcyclesIsoCokernel.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hS.firstMappedHomologyKernelIso_hom_ι H, Iso.inv_hom_id_assoc]

/-- The actual cokernel error is the second native homology quotient of the mapped kernel. -/
@[reassoc]
theorem cokernelπ_secondMappedHomologyCokernelIso_inv :
    cokernel.π B ≫ (hS.secondMappedHomologyCokernelIso H).inv =
      T₂.cyclesIsoKernel.inv ≫ T₂.homologyπ := by
  rw [← cancel_epi T₂.cyclesIsoKernel.hom]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← hS.homologyπ_secondMappedHomologyCokernelIso_hom H, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.ComposableArrows.Exact
