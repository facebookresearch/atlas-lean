/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.FiniteMultitapeComputations

/-!
# Finite multitape computations with full-tape binary output: tests
-/

namespace CSLibExtTest.TheoryOfComputation.FiniteMultitapeComputations

open Cslib.FiniteMultitapeComputationsWanted

-- The machine with one state, one tape, the three base symbols and no transitions.
private def idle : Machine := ⟨0, 0, 0, fun _ _ => none⟩

-- The machine with one state, one tape, the three base symbols and no transitions is halted from
-- the start, with its input on tape zero, so at time `0` it outputs its input. Every language
-- therefore reduces to itself in polynomial time.
theorem polytimeManyOne_refl (L : Language Bool) :
    finite_multitape_computations.1.polytimeManyOne L L := by
  obtain ⟨hinit, hhalt, -, hrun, -, hout, -, hred, -⟩ := finite_multitape_computations.2
  rw [hred]
  refine ⟨idle, 0, 0, fun w => ⟨0, by simp, w, ?_, Iff.rfl⟩⟩
  rw [hout, hrun, hhalt, hinit]
  exact ⟨rfl, fun z => by simp⟩

end CSLibExtTest.TheoryOfComputation.FiniteMultitapeComputations
