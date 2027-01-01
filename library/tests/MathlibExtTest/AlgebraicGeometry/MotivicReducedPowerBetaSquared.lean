/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicReducedPowerBetaSquared

/-!
# Tests for the motivic Bockstein square

The mod-ℓ cone comparison suffices, even at modulus zero and at composite moduli.
-/

open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels MotivicBocksteinModels
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem D G P E C A R} {N : NisTensorSystem k}
  {B : CoefficientComplexSystem D G P E C A R S T N} {F : ReducedFreeNisSystem k}
  (X : PointedSpaces (k := k)) (q : ℤ)

example (M : CoefficientConeSource B (modSequence 0) q)
    (u : ReducedCohomology B F X (-1) q (ModCoefficients 0)) :
    bockstein B 0 F X (-1 + 1) q M (bockstein B 0 F X (-1) q M u) = 0 :=
  beta_squared X (-1) q M u

example (M : CoefficientConeSource B (modSequence 4) q)
    (u : ReducedCohomology B F X 0 q (ModCoefficients 4)) :
    bockstein B 4 F X 1 q M (bockstein B 4 F X 0 q M u) = 0 :=
  beta_squared X 0 q M u
