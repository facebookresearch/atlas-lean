/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.RingDivision
import MathlibExt.RingTheory.PowerSeries.DFinite

/-!
# Degree-one test for algebraic D-finiteness

The series $y=x$ satisfies the irreducible equation $Y-x=0$ and the differential equation
$xy'-y=0$ over the rationals.
-/

open Polynomial PowerSeries

example : ∃ P : Polynomial ℚ[X], Irreducible P ∧ P.natDegree = 1 ∧
    aeval (PowerSeries.X : ℚ⟦X⟧) P = 0 := by
  refine ⟨Polynomial.X - Polynomial.C Polynomial.X, irreducible_X_sub_C _,
    natDegree_X_sub_C _, ?_⟩
  rw [map_sub, aeval_X, aeval_C, PowerSeries.algebraMap_apply']
  simp

example : IsDFiniteOfOrder (PowerSeries.X : ℚ⟦X⟧) 1 := by
  refine ⟨fun j => if j = 1 then Polynomial.X else -1, by simp, ?_⟩
  simp [Finset.sum_range_succ]
