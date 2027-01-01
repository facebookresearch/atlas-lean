/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSourceIsotropicBoundary

/-!
# The zero closed form admits an isotropic structure in every degree
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedSourceFibreFrames
open MathlibExt.AlgebraicGeometry.DerivedIsotropicResidues
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open WantedExt.AlgebraicGeometry.DerivedSourceFibreWanted
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k] [Algebra ℚ k]
    {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
    {NC : NegativeCyclicDiagram D.functor (2 : ℤ)} {N : ShuffleAlgebraFunctor k}
    {S : AffineScalarSystem N} {M : AffineModuleFibration N S} {U : RegularUnitSystem M}
    {R : RawModuleRealization M} {L : CochainLiftModel k}

example {X Y : Prestack k} {f : X ⟶ Y}
    (F : RelativeSourceFrame (U := U) (R := R) (L := L) (D := D) (NC := NC) f) (n : ℤ) :
    Nonempty (SourceIsotropicStructure F n (zeroForm F.target.forms n)) := by
  have h : IsotropicPath F.domain.forms n
      ((closedPullback f F.target.forms F.domain.forms n).app (op ⦋0⦌)
        (zeroForm F.target.forms n)) := by
    rw [closedPullback_zero]
    exact SSet.Edge.id _
  exact ⟨⟨h, native_isotropic_boundary F n (zeroForm F.target.forms n) h⟩⟩
