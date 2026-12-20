/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundary
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import MathlibExt.CategoryTheory.Limits.KernelComparisonComposition

/-!
# Coefficient transport of an exact four-term boundary

For an exact four-term sequence and an additive coefficient functor, the native cokernel
comparison, the mapped boundary chart and the native kernel comparison give a map from the
first mapped cokernel to the last mapped kernel. Its monicity and epimorphy detect exactness
at the two different interior mapped terms. The map is defined without a preservation premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact) (H : C ⥤ D) [H.Additive]

local notation "u" => S.map' 0 1
local notation "d" => S.map' 1 2
local notation "v" => S.map' 2 3

/-- The transported boundary comparison uses the two native comparisons and the earned chart. -/
def fourTermBoundaryTransport : cokernel (H.map u) ⟶ kernel (H.map v) :=
  cokernelComparison u H ≫ H.map hS.fourTermBoundaryIso.hom ≫ kernelComparison v H

/-- The transported comparison retains the mapped original middle map on representatives. -/
@[reassoc]
theorem fourTermBoundaryTransport_π_ι :
    cokernel.π (H.map u) ≫ hS.fourTermBoundaryTransport H ≫ kernel.ι (H.map v) =
      H.map d := by
  simp only [fourTermBoundaryTransport, Category.assoc,
    π_comp_cokernelComparison_assoc, kernelComparison_comp_ι]
  rw [← H.map_comp, ← H.map_comp, hS.fourTermBoundaryIso_π_ι]

/-- The mapped kernel lift is the mapped quotient projection followed by boundary transport. -/
@[reassoc]
theorem fourTermBoundaryTransport_π :
    cokernel.π (H.map u) ≫ hS.fourTermBoundaryTransport H =
      kernel.lift (H.map v) (H.map d)
        (by rw [← H.map_comp, hS.toIsComplex.zero' 1 2 3, H.map_zero]) := by
  apply (cancel_mono (kernel.ι (H.map v))).1
  rw [Category.assoc, hS.fourTermBoundaryTransport_π_ι, kernel.lift_ι]

/-- The mapped cokernel descent is boundary transport followed by the native kernel inclusion. -/
theorem fourTermBoundaryTransport_desc :
    hS.fourTermBoundaryTransport H ≫ kernel.ι (H.map v) =
      cokernel.desc (H.map u) (H.map d)
        (by rw [← H.map_comp, hS.toIsComplex.zero' 0 1 2, H.map_zero]) := by
  apply (cancel_epi (cokernel.π (H.map u))).1
  rw [← Category.assoc, hS.fourTermBoundaryTransport_π_ι, cokernel.π_desc]

/-- Monicity of transport detects exactness at the first interior mapped term. -/
theorem fourTermBoundaryTransport_mono_iff :
    Mono (hS.fourTermBoundaryTransport H) ↔ ((hS.sc' 0 1 2).map H).Exact := by
  rw [ShortComplex.exact_iff_mono_cokernel_desc]
  constructor
  · intro h
    letI : Mono (hS.fourTermBoundaryTransport H) := h
    rw [← hS.fourTermBoundaryTransport_desc]
    infer_instance
  · intro h
    haveI : Mono (hS.fourTermBoundaryTransport H ≫ kernel.ι (H.map v)) := by
      rw [hS.fourTermBoundaryTransport_desc]
      exact h
    exact mono_of_mono (hS.fourTermBoundaryTransport H) (kernel.ι (H.map v))

/-- Epimorphy of transport detects exactness at the second interior mapped term. -/
theorem fourTermBoundaryTransport_epi_iff :
    Epi (hS.fourTermBoundaryTransport H) ↔ ((hS.sc' 1 2 3).map H).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  constructor
  · intro h
    letI : Epi (hS.fourTermBoundaryTransport H) := h
    rw [← hS.fourTermBoundaryTransport_π]
    infer_instance
  · intro h
    haveI : Epi (cokernel.π (H.map u) ≫ hS.fourTermBoundaryTransport H) := by
      rw [hS.fourTermBoundaryTransport_π]
      exact h
    exact epi_of_epi (cokernel.π (H.map u)) (hS.fourTermBoundaryTransport H)

/-- Both interior exactness conditions characterize an invertible transported boundary. -/
theorem fourTermBoundaryTransport_isIso_iff :
    IsIso (hS.fourTermBoundaryTransport H) ↔
      ((hS.sc' 0 1 2).map H).Exact ∧ ((hS.sc' 1 2 3).map H).Exact := by
  constructor
  · intro h
    letI : IsIso (hS.fourTermBoundaryTransport H) := h
    exact ⟨(hS.fourTermBoundaryTransport_mono_iff H).1 inferInstance,
      (hS.fourTermBoundaryTransport_epi_iff H).1 inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    letI : Mono (hS.fourTermBoundaryTransport H) := (hS.fourTermBoundaryTransport_mono_iff H).2 h₁
    letI : Epi (hS.fourTermBoundaryTransport H) := (hS.fourTermBoundaryTransport_epi_iff H).2 h₂
    exact isIso_of_mono_of_epi _

variable (H' : C ⥤ D) [H'.Additive] (η : H ⟶ H')

/-- Coefficient transformations commute with the transported quotient-kernel boundary. -/
theorem fourTermBoundaryTransport_coefficient_naturality :
    cokernel.map (H.map u) (H'.map u) (η.app (S.obj' 0)) (η.app (S.obj' 1))
        (η.naturality u) ≫ hS.fourTermBoundaryTransport H' =
      hS.fourTermBoundaryTransport H ≫
        kernel.map (H.map v) (H'.map v) (η.app (S.obj' 2)) (η.app (S.obj' 3))
          (η.naturality v) := by
  apply (cancel_mono (kernel.ι (H'.map v))).1
  apply (cancel_epi (cokernel.π (H.map u))).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, kernel.map,
    kernel.lift_ι_assoc, hS.fourTermBoundaryTransport_π_ι_assoc,
    hS.fourTermBoundaryTransport_π_ι]
  exact (η.naturality d).symm

variable {E : Type*} [Category* E] [Abelian E] (K : D ⥤ E) [K.Additive]

/-- Coefficient composition factors through the intermediate transported boundary. -/
theorem fourTermBoundaryTransport_comp_functors :
    hS.fourTermBoundaryTransport (H ⋙ K) =
      cokernelComparison (H.map u) K ≫ K.map (hS.fourTermBoundaryTransport H) ≫
        kernelComparison (H.map v) K := by
  simp only [fourTermBoundaryTransport, cokernelComparison_comp_functors,
    kernelComparison_comp_functors, Functor.comp_map, K.map_comp, Category.assoc]

variable [PreservesColimit (parallelPair u 0) H]

/-- Preserving the first cokernel makes the boundary chart detect preservation
of the last kernel. -/
theorem fourTermBoundaryTransport_isIso_iff_kernelComparison :
    IsIso (hS.fourTermBoundaryTransport H) ↔ IsIso (kernelComparison v H) := by
  let p := cokernelComparison u H ≫ H.map hS.fourTermBoundaryIso.hom
  haveI : IsIso p := by dsimp [p]; infer_instance
  have hp : hS.fourTermBoundaryTransport H = p ≫ kernelComparison v H := rfl
  constructor
  · intro h
    letI : IsIso (hS.fourTermBoundaryTransport H) := h
    have he : kernelComparison v H = (asIso p).inv ≫ hS.fourTermBoundaryTransport H := by
      rw [hp, IsIso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  · intro h
    letI : IsIso (kernelComparison v H) := h
    rw [hp]
    infer_instance

end CategoryTheory.ComposableArrows.Exact
