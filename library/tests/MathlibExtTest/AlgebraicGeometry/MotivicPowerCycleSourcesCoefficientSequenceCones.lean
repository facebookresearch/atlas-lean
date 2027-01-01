/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesCoefficientSequenceCones

/-!
# Tests for the motivic coefficient cones
-/

set_option autoImplicit false
public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.MotivicPowerCycleSourcesCoefficientSequenceCones

open CategoryTheory MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicBocksteinModels NisnevichTransferModels EffectiveMotivicComplexModels
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem D G P E C A R} {N : NisTensorSystem k}
  (B : CoefficientComplexSystem D G P E C A R S T N)

example : firstMap B (integralSequence 2) (-1) ≫ secondMap B (integralSequence 2) (-1) = 0 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (motivicCoefficientSequenceCones B 2 (-1)).1.zero

example (ell : ℕ) [Fact ell.Prime] (q : ℤ)
    (h : firstMap B (modSequence ell) q ≫ secondMap B (modSequence ell) q = 0) :
    QuasiIso (coefficientConeComparison B (modSequence ell) q h) :=
  (motivicCoefficientSequenceCones B ell q).2.quasi

#print axioms motivicCoefficientSequenceCones

end MathlibExtTest.AlgebraicGeometry.MotivicPowerCycleSourcesCoefficientSequenceCones
