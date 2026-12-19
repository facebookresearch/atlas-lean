/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReverseMinkowski
import MathlibExt.NumberTheory.ReverseMinkowski.Stability
import MathlibExt.NumberTheory.ReverseMinkowski.StableCase
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice

open MathlibExt.NumberTheory.ReverseMinkowskiWanted.ReverseMinkowski MathlibExt.GeometryOfNumbers
open Module Real

-- The reverse Minkowski theorem for lattices of `ℝⁿ`.
example {n : ℕ} (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ]
    (hℒ : IsZLattice ℝ ℒ) (h : ∀ ℒ' (_ : ℒ' ≤ ℒ) [DiscreteTopology ℒ'], determinant ℒ' ≥ 1) :
    ρ (1 / (10 * (log n + 2))) ℒ ≤ 3 / 2 :=
  theorem_1_2 ℒ hℒ h

-- The two definitions of the determinant agree.
example {n : ℕ} (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology ℒ] :
    determinant ℒ = latticeDet ℒ :=
  sqrt_det_transpose_mul_eq_latticeDet ℒ

-- The parameter `10 (log n + 2)` is positive.
example (n : ℕ) : 0 < revMinkParam n := revMinkParam_pos n

-- The reverse Minkowski bound in a finite-dimensional real inner product space, with no
-- measurable structure assumed.
example (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = n) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : ∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L') :
    latticeMass (1 / revMinkParam n) L ≤ 3 / 2 :=
  latticeMass_le_three_halves n E hE L h

-- Scaling twice composes the scalars, zero included.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (L : Submodule ℤ E) :
    scaleLattice 0 (scaleLattice c L) = scaleLattice (0 * c) L :=
  scaleLattice_scaleLattice 0 c L

-- A lattice spans its real span `W` as a lattice of `W`; containment in `W` is not assumed.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E)
    {L : Submodule ℤ E} (h : Submodule.span ℝ (L : Set E) = W) :
    Submodule.span ℝ ((L.comap (W.subtype.restrictScalars ℤ) : Submodule ℤ W) : Set W) = ⊤ :=
  span_comap_subtype_eq_top W h
