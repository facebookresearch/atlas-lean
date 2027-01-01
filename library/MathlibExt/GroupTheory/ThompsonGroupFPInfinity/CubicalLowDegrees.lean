/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.HalfLine
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The first two cubical differentials for elementary splits

The square associated to `i < j` compares splitting leaf `j` and then leaf `i`
with splitting `i` followed by leaf `j+1`. Its oriented boundary has four
edges over the integral group ring.
-/

@[expose] public section

namespace ThompsonPL

/-- The integral group ring of the half-line model. -/
abbrev GroupRing := MonoidAlgebra ℤ splitGroup

/-- The basis vector of the group ring indexed by an elementary split. -/
noncomputable def ringGen (i : ℕ) : GroupRing := MonoidAlgebra.of ℤ splitGroup (splitGen i)

private theorem ringGen_slide {i j : ℕ} (h : i < j) :
    ringGen j * ringGen i = ringGen i * ringGen (j + 1) := by
  simpa only [ringGen, map_mul] using congrArg (MonoidAlgebra.of ℤ splitGroup) (splitGen_slide h)

/-- Square cells are indexed by ordered pairs of distinct splits, smaller index first. -/
abbrev Square := {p : ℕ × ℕ // p.1 < p.2}

/-- The boundary of an edge is its terminal vertex minus its initial vertex. -/
noncomputable def boundaryOne : (ℕ →₀ GroupRing) →ₗ[GroupRing] GroupRing :=
  Finsupp.linearCombination GroupRing (fun i ↦ ringGen i - 1)

/-- The four oriented faces of one square. -/
noncomputable def squareBoundary (p : Square) : ℕ →₀ GroupRing :=
  Finsupp.single (p.val.2 + 1) (ringGen p.val.1) - Finsupp.single p.val.2 1 -
    Finsupp.single p.val.1 (ringGen p.val.2) + Finsupp.single p.val.1 1

/-- The second differential extends the square boundary by group-ring linearity. -/
noncomputable def boundaryTwo : (Square →₀ GroupRing) →ₗ[GroupRing] (ℕ →₀ GroupRing) :=
  Finsupp.linearCombination GroupRing squareBoundary

/-- The first differential vanishes on the oriented boundary of each square. -/
theorem boundaryOne_square (p : Square) : boundaryOne (squareBoundary p) = 0 := by
  simp only [boundaryOne, squareBoundary, map_add, map_sub, Finsupp.linearCombination_single,
    smul_eq_mul, one_mul, mul_sub, mul_one, ringGen_slide p.property]
  abel

/-- The two lowest cubical differentials compose to zero as linear maps. -/
theorem boundaryOne_comp_boundaryTwo : boundaryOne.comp boundaryTwo = 0 := by
  change boundaryOne ∘ₗ Finsupp.linearCombination GroupRing squareBoundary = 0
  have hz : boundaryOne ∘ squareBoundary = 0 := funext boundaryOne_square
  rw [← Finsupp.linearCombination_linear_comp, hz, Finsupp.linearCombination_zero]

end ThompsonPL
