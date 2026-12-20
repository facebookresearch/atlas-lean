/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactSequenceFamilyEvaluation
public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryTransport
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels

/-!
# Evaluation of the universal four-term boundary

Evaluation preserves both chosen kernel and cokernel charts. The transported global
boundary is the boundary of the evaluated exact sequence, with the same original
representative map. Universal connecting lifts also commute with evaluation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vE uE

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {S : ComposableArrows (J ⥤ E) 3} (hS : S.Exact)

local notation "u" => S.map' 0 1
local notation "d" => S.map' 1 2
local notation "v" => S.map' 2 3

/-- The global connecting factor evaluates to the pointwise factor after kernel comparison. -/
theorem fourTermConnectingLift_evaluation (j : J) :
    hS.fourTermConnectingLift.app j ≫ kernelComparison v ((evaluation J E).obj j) =
      ((exact_iff_evaluation S).1 hS j).fourTermConnectingLift :=
  map_lift_kernelComparison v ((evaluation J E).obj j) d (hS.toIsComplex.zero' 1 2 3)

/-- The transported global boundary is the canonical boundary of the evaluated exact sequence. -/
theorem fourTermBoundaryTransport_evaluation (j : J) :
    hS.fourTermBoundaryTransport ((evaluation J E).obj j) =
      ((exact_iff_evaluation S).1 hS j).fourTermBoundaryIso.hom := by
  apply (cancel_mono (kernel.ι (v.app j))).1
  apply (cancel_epi (cokernel.π (u.app j))).1
  rw [← Category.assoc, hS.fourTermBoundaryTransport_π_ι,
    ((exact_iff_evaluation S).1 hS j).fourTermBoundaryIso_π_ι]

/-- The evaluated quotient-kernel chart commutes with both native evaluation comparisons. -/
theorem fourTermBoundaryIso_evaluation_charts (j : J) :
    hS.fourTermBoundaryIso.hom.app j ≫
        (PreservesKernel.iso ((evaluation J E).obj j) v).hom =
      (PreservesCokernel.iso ((evaluation J E).obj j) u).hom ≫
        ((exact_iff_evaluation S).1 hS j).fourTermBoundaryIso.hom := by
  rw [← hS.fourTermBoundaryTransport_evaluation, fourTermBoundaryTransport,
    ← PreservesCokernel.iso_inv, PreservesKernel.iso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Evaluation of the boundary comparison is invertible by its constructed pointwise chart. -/
theorem fourTermBoundaryTransport_evaluation_isIso (j : J) :
    IsIso (hS.fourTermBoundaryTransport ((evaluation J E).obj j)) := by
  rw [hS.fourTermBoundaryTransport_evaluation]
  infer_instance

end CategoryTheory.ComposableArrows.Exact
