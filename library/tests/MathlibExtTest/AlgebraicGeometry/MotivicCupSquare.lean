/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicCupSquare

/-!
# Tests for the cup square of a reduced motivic cohomology class

The modulus need not be prime, and the degree may be negative. With integral coefficients, the cup
square of a class of odd degree is annihilated by two.
-/

open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels MotivicCycleProducts MotivicTensorOperations
open MotivicCohomologyProducts MotivicCupSquare

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  {D₀ : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D₀ G] [CorrespondenceAdditivity D₀ G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G} {S : TransferSheafificationModel D₀ G}
  {T : CycleComplexSystem D₀ G P E C A R} (B : CoefficientComplexSystem D₀ G P E C A R S T N)
  {J : TorusConcatenation A} {M₀ : SingularCycleProduct N T J} {Z : EilenbergZilberModel N}
  {V : NegativeTensorComparison N} (L : CoefficientMultiplicationSystem N T B M₀ Z V)
  (F : KFlatResolutionSystem N) (D : DerivedTensorSource N F) (H : DerivedTensorShifts N F D)
  (R₁ : ReducedFreeNisSystem k) (M : ReducedSmashComultiplication N R₁)
  (hF : IsFreeTensorComparison N F D R₁) (X : PointedSpaces (k := k))

example (u : ReducedCohomology B R₁ X (-3) 2 (ModuleCat.of ℤ (ULift.{1} (ZMod 9)))) :
    cupRing N B L F D H R₁ M hF (ULift.{1} (ZMod 9)) X (-3) 2 (-3) 2 u u = 0 :=
  cupRing_self_eq_zero N B L F D H R₁ M hF _ 9 (by decide) X (-3) 2 (by decide) u

example (u : ReducedCohomology B R₁ X 1 1 (ModuleCat.of ℤ (ULift.{1} ℤ))) :
    (2 : ℤ) • cupRing N B L F D H R₁ M hF (ULift.{1} ℤ) X 1 1 1 1 u u = 0 := by
  let W := ModuleCat.of ℤ (ULift.{1} ℤ)
  have h := cup_self N B L F D H R₁ M hF X 1 1 W W (ringCoefficientMultiplication (ULift.{1} ℤ))
    (fun a b => mul_comm (a : ULift.{1} ℤ) b) u
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul] at h
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.1 h
