/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import MathlibExt.AlgebraicGeometry.FormalSyntomicSiteModels

/-!
# K-injective resolutions on the quasisyntomic site

Fix a prime `p`, a field `C : CompletePadicField p`, and an integral base `B : IntegralBase p C`.
Every integer-indexed cochain complex of sheaves of `ℤ`-modules on the quasisyntomic site of
`B.ring` admits a functorial K-injective resolution.

## References

* [The Stacks project authors, *The Stacks Project*
  (Tag 079P)][stacks-project] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.SyntomicNearbyComparisons

open CategoryTheory MathlibExt.AlgebraicGeometry
open FormalGenericFibreModels FormalSyntomicSiteModels
open MathlibExt (FunctorialKInjective)

variable (p : ℕ) [Fact p.Prime] (C : CompletePadicField p) (B : IntegralBase p C)

/-- Functorial K-injective resolutions on the quasisyntomic sheaves, used to derive the formal
restriction of syntomic cochains. -/
public def qsynKInjectiveResolution : FunctorialKInjective (QsynSheaves p C B) := by
  have hCoefficients : IsGrothendieckAbelian.{1} (ModuleCat.{1} ℤ) :=
    IsGrothendieckAbelian.of_equivalence
      (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat).asEquivalence.symm
  have hLimits : Limits.HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have hSheaves : IsGrothendieckAbelian.{1} (QsynSheaves p C B) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} (QuasiSyntomicPrismSites.topology p B.ring)
      (ModuleCat.{1} ℤ)
  exact (CochainComplex.functorialKInjectiveResolution (QsynSheaves p C B)).toFunctorialKInjective

end WantedExt.AlgebraicGeometry.SyntomicNearbyComparisons
