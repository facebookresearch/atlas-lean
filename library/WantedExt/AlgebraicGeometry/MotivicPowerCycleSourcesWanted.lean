/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
public import MathlibExt.AlgebraicGeometry.MotivicPowerDescentModels
public import MathlibExt.AlgebraicGeometry.MotivicBocksteinModels
public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesIntegralCoefficientSequenceExact
public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesBocksteinEqReducedIntegral
public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesModCoefficientSequenceExact
public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesCoefficientSequenceCones

/-!
# Vector quotient, diagonal, cycle descent and coefficient requests

The vector quotient retains its torsor frame and original affine coordinates. The diagonal and
external power cycle descend along supplied quotients. A separate request lifts the descended
diagonal cycle to the pullback bundle. The coefficient comparison concerns both mapping cones.

Source: Voevodsky, arXiv:math/0107109v1, Construction 5.3 and Sections 6/9 (not read; unverified).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicFinitePermutationModels MotivicPermutationBundleModels
open MotivicFinitePowerCycles MotivicPowerQuotientModels MotivicPowerDescentModels
open MotivicBocksteinModels PointedMotivicModels ReducedMotivicCohomologyModels
open NisnevichTransferModels EffectiveMotivicComplexModels MotivicTorusClassModels

/-- Construct the vector quotient with every original affine coordinate and torsor frame fixed. -/
def_wanted vectorPowerQuotient (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (A : StandardSchemes P) (i : ℕ) :
    {V : VectorQuotient P U r A i // V.IsNormalized P U r}

/-- Construct the unique descended cycle of the literal external power and original target quotient. -/
def_wanted powerCycleDescent (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) [IsAffine X.scheme.left] (Q : PowerQuotient P U r X)
    (D : CompositionSystem k) (G : GraphSystem k) (R : Type 1) [CommRing R]
    (A : StandardSchemes P) (i : ℕ) (V : VectorQuotient P U r A i)
    (hV : V.IsNormalized P U r)
    (z : CoefficientCycles X (A.affine i) R) (E : ExternalSystem P) :
    CycleDescent P U r Q D G R A i V z E

/-- Lift the original descended diagonal cycle to that same actual relative bundle. -/
def_wanted relativePowerCycle (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) [IsAffine X.scheme.left] (Q : PowerQuotient P U r X)
    (D : CompositionSystem k) (G : GraphSystem k) (R : Type 1) [CommRing R]
    (A : StandardSchemes P) (i : ℕ) (V : VectorQuotient P U r A i)
    (hV : V.IsNormalized P U r)
    (z : CoefficientCycles X (A.affine i) R) (E : ExternalSystem P)
    (B : CycleDescent P U r Q D G R A i V z E) (d : DiagonalDescent P U r Q)
    (W : PullbackPowerBundle P U r A i V (X := X)) : RelativePowerCycle P U r Q D G R A i V z B d W

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R)} {N : NisTensorSystem k}
  (B : CoefficientComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted
