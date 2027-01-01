/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanHardness
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Emit

/-!
# Tests of the geometric traveling salesman reduction
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman

open Layout

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec geometricTravelingSalesmanDec :=
  satDec_polyManyOneRed_geometricTravelingSalesman

-- The empty conjunction gives a single point and a positive budget.
example : emit [] = ([pack (0, 0)], 1) := by decide

-- One variable, one positive unit clause, including padding and frame.
example : let x := emit [true, false, true, false, true, false]
    x.1.length = 250 ∧ x.2 = 1510 := by decide +kernel

example : GeometricTravelingSalesmanFeasible (instanceOf 1 1 (matrix 1 [true, false])) := by
  apply ((board_correct 1 1 (by decide) _).mpr ?_).2
  refine ⟨fun _ => true, fun j hj => ⟨0, by decide, ?_⟩⟩
  obtain rfl : j = 0 := by omega
  decide

-- The two opposite unit clauses cannot both use their double detour.
example : ¬GeometricTravelingSalesmanFeasible
    (instanceOf 1 2 (matrix 1 [true, false, false, true])) := by
  intro h
  obtain ⟨a, ha⟩ := (board_correct 1 2 (by decide) _).mp ⟨instance_wf _ _ _, h⟩
  obtain ⟨i, _, hi⟩ := ha 0 (by decide)
  obtain ⟨j, _, hj⟩ := ha 1 (by decide)
  have h₀ : i = 0 := by by_contra hn; simp [matrix, show ¬i < 1 by omega] at hi
  have h₁ : j = 0 := by by_contra hn; simp [matrix, show ¬j < 1 by omega] at hj
  subst i j
  cases he : a 0 <;> simp [matrix, he] at hi hj

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman
