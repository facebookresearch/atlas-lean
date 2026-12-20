/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermFamilyBoundary
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Colimit transport of universal exact-family boundaries

Colimits always preserve the first cokernel. The transported boundary is invertible
precisely when the colimit functor preserves the relevant last kernel. Equivalently,
both interior aggregate rows are exact. Exact colimits, including filtered colimits
of modules, supply the required kernel preservation from native structural instances.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vE uE

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasColimitsOfShape J E]
  {S : ComposableArrows (J ⥤ E) 3} (hS : S.Exact)

local notation "H" => colim (J := J) (C := E)

/-- The colimit boundary comparison retains every aggregate middle-map representative. -/
@[reassoc]
theorem fourTermColimitBoundary_π_ι :
    cokernel.π (H.map (S.map' 0 1)) ≫ hS.fourTermBoundaryTransport H ≫
        kernel.ι (H.map (S.map' 2 3)) = H.map (S.map' 1 2) :=
  hS.fourTermBoundaryTransport_π_ι H

/-- The colimit comparison is invertible exactly when the relevant kernel comparison is. -/
theorem fourTermColimitBoundary_isIso_iff_kernel :
    IsIso (hS.fourTermBoundaryTransport H) ↔
      IsIso (kernelComparison (S.map' 2 3) H) :=
  hS.fourTermBoundaryTransport_isIso_iff_kernelComparison H

/-- Both aggregate interior rows characterize invertibility of the colimit boundary. -/
theorem fourTermColimitBoundary_isIso_iff_exact_rows :
    IsIso (hS.fourTermBoundaryTransport H) ↔
      ((hS.sc' 0 1 2).map H).Exact ∧ ((hS.sc' 1 2 3).map H).Exact :=
  hS.fourTermBoundaryTransport_isIso_iff H

/-- Exact colimits preserve the universal boundary by preserving its defining kernel. -/
theorem fourTermColimitBoundary_isIso_of_exact_colimits [HasExactColimitsOfShape J E] :
    IsIso (hS.fourTermBoundaryTransport H) := by
  apply (hS.fourTermColimitBoundary_isIso_iff_kernel).2
  infer_instance

end CategoryTheory.ComposableArrows.Exact

universe u

namespace ModuleCat

open CategoryTheory Limits

variable {R : Type u} [Ring R] {J : Type u} [SmallCategory J] [IsFiltered J]
  {S : ComposableArrows (J ⥤ ModuleCat.{u} R) 3} (hS : S.Exact)

/-- Native exactness of filtered module colimits preserves every exact-family boundary. -/
theorem filtered_fourTermBoundary_isIso :
    IsIso (hS.fourTermBoundaryTransport (colim (J := J) (C := ModuleCat.{u} R))) :=
  hS.fourTermColimitBoundary_isIso_of_exact_colimits

/-- The first interior row of a filtered exact module family remains exact after aggregation. -/
theorem filtered_fourTerm_first_exact :
    ((hS.sc' 0 1 2).map (colim (J := J) (C := ModuleCat.{u} R))).Exact :=
  ((hS.fourTermBoundaryTransport_isIso_iff _).1 (filtered_fourTermBoundary_isIso hS)).1

/-- The second interior row of a filtered exact module family remains exact after aggregation. -/
theorem filtered_fourTerm_second_exact :
    ((hS.sc' 1 2 3).map (colim (J := J) (C := ModuleCat.{u} R))).Exact :=
  ((hS.fourTermBoundaryTransport_isIso_iff _).1 (filtered_fourTermBoundary_isIso hS)).2

end ModuleCat
