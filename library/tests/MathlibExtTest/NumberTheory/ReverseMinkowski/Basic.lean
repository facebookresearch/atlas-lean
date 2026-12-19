/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReverseMinkowski.DetFinite
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeDet
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeMass
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice
import MathlibExt.NumberTheory.ReverseMinkowski.Voronoi

open MathlibExt.GeometryOfNumbers Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- The Gaussian mass of a discrete subgroup is finite and at least one.
example (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    Summable fun y : L ↦ gaussWeight s (y : E) :=
  summable_gaussWeight L hs

example (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    1 ≤ latticeMass s L :=
  one_le_latticeMass L hs

-- Splitting along a primitive sublattice can only increase the Gaussian mass.
example {L L' : Submodule ℤ E} [DiscreteTopology L] (hp : IsPrimitive L L') {s : ℝ}
    (hs : 0 < s) :
    latticeMass s L ≤ latticeMass s L' * latticeMass s (quotLattice L L') :=
  latticeMass_le_mul_quotLattice hp hs

-- Only finitely many determinants of sublattices lie below a bound.
example (L : Submodule ℤ E) [DiscreteTopology L] (D : ℝ) :
    ((fun L' : Submodule ℤ E ↦ latticeDet L') '' {L' | L' ≤ L ∧ latticeDet L' ≤ D}).Finite :=
  finite_latticeDet_le L D

-- The lattice spanned by one nonzero vector has determinant its norm.
example {y : E} (hy : y ≠ 0) : latticeDet (Submodule.span ℤ {y}) = ‖y‖ :=
  latticeDet_span_singleton hy

-- A lattice has full rank in its real span, and a quotient lattice has full rank in the
-- orthogonal complement, whichever discreteness instances are in scope.
example (L' : Submodule ℤ E) [DiscreteTopology L']
    [DiscreteTopology (L'.comap ((Submodule.span ℝ (L' : Set E)).subtype.restrictScalars ℤ))] :
    IsZLattice ℝ (L'.comap ((Submodule.span ℝ (L' : Set E)).subtype.restrictScalars ℤ)) :=
  isZLattice_comap_span L'

example {L L' : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (hp : IsPrimitive L L')
    [DiscreteTopology ((quotLattice L L').comap
      ((Submodule.span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ))] :
    IsZLattice ℝ ((quotLattice L L').comap
      ((Submodule.span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ)) :=
  isZLattice_comap_quotLattice hp

-- The polar body of a set in a ball contains a ball.
example {K : Set E} (hK : K ⊆ Metric.closedBall 0 2) : Metric.ball (0 : E) 2⁻¹ ⊆ innerPolar K :=
  ball_subset_innerPolar two_pos hK

-- Nonzero vectors of a stable lattice have norm at least one.
example {L : Submodule ℤ E} (hL : IsStable L) {y : E} (hyL : y ∈ L) (hy : y ≠ 0) :
    1 ≤ ‖y‖ :=
  one_le_norm_of_isStable hL hyL hy

variable [MeasurableSpace E] [BorelSpace E]

-- For `s > 0` the Gaussian measure is a probability measure.
example {s : ℝ} (hs : 0 < s) : gaussMass s (Set.univ : Set E) = 1 :=
  gaussMass_univ hs

example {s : ℝ} (hs : 0 < s) (S : Set E) : 0 ≤ gaussMass s S ∧ gaussMass s S ≤ 1 :=
  ⟨gaussMass_nonneg hs S, gaussMass_le_one hs S⟩

-- The Gaussian weight has integral `sⁿ`.
example {s : ℝ} (hs : 0 < s) : ∫ x : E, gaussWeight s x = s ^ finrank ℝ E :=
  integral_gaussWeight hs

-- The Gaussian mass of a lattice times the Gaussian mass of its Voronoi cell is at most one.
example (L : Submodule ℤ E) {s : ℝ} (hs : 0 < s) :
    latticeMass s L * gaussMass s (voronoiCell L) ≤ 1 :=
  latticeMass_mul_gaussMass_voronoiCell_le L hs

-- The Voronoi cell has the largest Gaussian mass among bodies whose lattice translates pack.
example (L : Submodule ℤ E) [DiscreteTopology L] {K : Set E}
    (hK : MeasureTheory.NullMeasurableSet K)
    (hpack : ∀ y ∈ L, y ≠ 0 → MeasureTheory.volume (K ∩ (y +ᵥ K)) = 0) {s : ℝ} (hs : 0 < s) :
    gaussMass s K ≤ gaussMass s (voronoiCell L) :=
  gaussMass_le_gaussMass_voronoiCell L hK hpack hs
