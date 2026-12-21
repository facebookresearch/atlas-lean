/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MotivicNativeCircleOrientation
import Batteries.Tactic.Lint

/-!
# Checks for the native circle orientation

Reversing the generator in the reduced chain group must negate the original point cycle.
The evaluation uses the same shift comparison as the specified positive edge.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory Opposite MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels MotivicCycleProducts MotivicPowerSuspensions
open WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted (nativeCircleOrientation)
open scoped Simplicial

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R₀ : RepresentableSystem D₀ G₀} {S₀ : TransferSheafificationModel D₀ G₀}
  (T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀)) (F : ReducedFreeNisSystem k)

example (U : (SmoothScheme k)ᵒᵖ) (t : ((𝟙_ (Spaces (k := k))).obj U).obj (op ⦋1⦌)) :
    (((nativeCircleOrientation (S₀ := S₀) T F).map.f (-1) ≫
        rawCircleTarget (S₀ := S₀) T).hom.app U) (-(reducedCircleEdge F U t)) =
      -(singularClass T 0 (op ⦋0⦌) U.unop
        (graphCycle G₀ (MotivicFinitePowerCycles.unitMap P
          (P.obj (A.simplex.obj ⦋0⦌) U.unop) ≫ A.torusUnit.inv))) := by
  rw [map_neg, (nativeCircleOrientation (S₀ := S₀) T F).edge]

#print axioms WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted.nativeCircleOrientation
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MotivicNativeCircleOrientation
