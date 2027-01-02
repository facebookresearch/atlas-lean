/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConjugateOppositeRing

/-!
# Invertibility and reversed multiplication for the conjugate β-map

Let `M` be an `n`-dimensional complex manifold with sheafification for rings and complex modules,
a compact-sheaf source, and an Ind-space source. Given both differential β-sources for its
conjugate analytic coefficients and a canonical carrier `c`, the examples check that `c.betaMap`
is invertible and that multiplying in `DbarOp n M` before applying it agrees with mapping both
factors, interchanging them by the braiding, and multiplying in `Dbar n M`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonObj TopologicalSpace
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts NativeTemperedHolomorphicModels
open WantedExt.AlgebraicGeometry.NativeAnalyticIndConstructionWanted
open scoped Manifold ContDiff

variable (M : Type) [TopologicalSpace M]
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ (TopCat.of M)] [IndSpaceSource (TopCat.of M)]
  (n : ℕ) [ChartedSpace (TemperedDistributionSectionModels.ComplexCoordinates n) M]
  [IsManifold 𝓘(ℂ, TemperedDistributionSectionModels.ComplexCoordinates n) ∞ M]
  [DifferentialBetaSource M (analyticConjugateCoefficients n M)]
  [OppositeDifferentialBetaSource M (analyticConjugateCoefficients n M)]
  (c : CanonicalOppositeRings.CanonicalOppositeCarrier M (analyticConjugateCoefficients n M))

example : IsIso c.betaMap := by
  let s := actual_conjugate_opposite_ring M n c
  rw [← show s.val.carrier.hom = c.betaMap from s.property]
  infer_instance

example : μ[(DbarOp n M).X] ≫ c.betaMap = (c.betaMap ⊗ₘ c.betaMap) ≫
    (β_ (Dbar n M).X (Dbar n M).X).hom ≫ μ[(Dbar n M).X] := by
  let s := actual_conjugate_opposite_ring M n c
  rw [← show s.val.carrier.hom = c.betaMap from s.property]
  exact s.val.multiplication
