/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReverseMinkowski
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
