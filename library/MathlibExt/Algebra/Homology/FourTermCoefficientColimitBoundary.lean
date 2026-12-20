/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FourTermCoefficientDiagramBoundary
public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryColimits

/-!
# Kernel loss in a colimit of coefficient functors

Each coefficient functor preserves the designated original cokernel and kernel, so its
boundary is invertible. The colimit coefficient functor can still lose the kernel.
The native comparison of this single diagram kernel precisely detects invertibility
of the aggregate coefficient boundary; no aggregate exactness assumption is imposed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasColimitsOfShape J D]
  {S : ComposableArrows C 3} (hS : S.Exact)
  (H : J ⥤ (C ⥤ D)) [∀ j : J, (H.obj j).Additive]

local notation "K" => colim (J := J) (C := D)

/-- The aggregate coefficient boundary factors through the actual family boundary and
native charts. -/
theorem coefficientColimitBoundary_factor :
    hS.fourTermBoundaryTransport (H.flip ⋙ K) =
      cokernelComparison (H.flip.map (S.map' 0 1)) K ≫
        K.map (hS.fourTermBoundaryTransport H.flip) ≫
          kernelComparison (H.flip.map (S.map' 2 3)) K :=
  hS.fourTermBoundaryTransport_comp_functors H.flip K

variable [∀ j : J, PreservesColimit (parallelPair (S.map' 0 1) 0) (H.obj j)]
  [∀ j : J, PreservesLimit (parallelPair (S.map' 2 3) 0) (H.obj j)]

/-- Only the aggregate diagram-kernel comparison can obstruct invertibility of the
coefficient colimit. -/
theorem coefficientColimitBoundary_isIso_iff :
    IsIso (hS.fourTermBoundaryTransport (H.flip ⋙ K)) ↔
      IsIso (kernelComparison (H.flip.map (S.map' 2 3)) K) := by
  letI : IsIso (hS.fourTermBoundaryTransport H.flip) := hS.coefficientBoundary_global_isIso H
  let p := cokernelComparison (H.flip.map (S.map' 0 1)) K ≫
    K.map (hS.fourTermBoundaryTransport H.flip)
  haveI : IsIso p := by dsimp only [p]; infer_instance
  have hp : hS.fourTermBoundaryTransport (H.flip ⋙ K) =
      p ≫ kernelComparison (H.flip.map (S.map' 2 3)) K :=
    hS.coefficientColimitBoundary_factor H
  constructor
  · intro h
    letI : IsIso (hS.fourTermBoundaryTransport (H.flip ⋙ K)) := h
    have he : kernelComparison (H.flip.map (S.map' 2 3)) K =
        inv p ≫ hS.fourTermBoundaryTransport (H.flip ⋙ K) := by
      rw [hp, IsIso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  · intro h
    letI : IsIso (kernelComparison (H.flip.map (S.map' 2 3)) K) := h
    rw [hp]
    infer_instance

/-- Exact colimits preserve the boundary of every coefficient diagram with these original charts. -/
theorem coefficientColimitBoundary_isIso_of_exact_colimits [HasExactColimitsOfShape J D] :
    IsIso (hS.fourTermBoundaryTransport (H.flip ⋙ K)) := by
  apply (hS.coefficientColimitBoundary_isIso_iff H).2
  infer_instance

end CategoryTheory.ComposableArrows.Exact
