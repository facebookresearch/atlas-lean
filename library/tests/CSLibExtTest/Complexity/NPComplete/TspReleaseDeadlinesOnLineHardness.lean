/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineHardness
import CSLibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLineMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to TSP WITH RELEASE TIMES AND DEADLINES ON A LINE
-/

namespace CSLibExtTest.Complexity.NPComplete.TspReleaseDeadlinesOnLineHardness

open MetaMathlibExt.Complexity.NPComplete.TspReleaseDeadlinesOnLine
open Cslib.Complexity

-- Together with membership in NP, the reduction makes the problem NP-complete.
example : NPComplete tspReleaseDeadlinesOnLineDec :=
  NPComplete.mk tspReleaseDeadlinesOnLine_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_tspReleaseDeadlinesOnLine)

-- The reduction sends the empty formula, which every assignment satisfies, to an instance with a
-- feasible schedule, and a formula with an empty clause to an instance without one.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    tspReleaseDeadlinesOnLineDec (f (Cslib.CookLevin.encodeCNF [])) = true ∧
    tspReleaseDeadlinesOnLineDec (f (Cslib.CookLevin.encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_tspReleaseDeadlinesOnLine
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨_, hv⟩ := (DenseSAT.ToBinary.satDec_encodeCNF _).mp hs
    simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.TspReleaseDeadlinesOnLineHardness
