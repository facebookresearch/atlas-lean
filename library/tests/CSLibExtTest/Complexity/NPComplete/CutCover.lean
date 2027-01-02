/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CutCover
import CSLibExt.Computability.Complexity.Basic

/-!
# Tests for the reduction from SAT to CUT COVER

The tests use the exact statement and its consequences. The reduction is a polynomial-time map
that sends satisfiable formulas to yes-instances and everything else to no-instances. With the
proof that CUT COVER is in NP, it makes CUT COVER NP-hard and NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.CutCover

open MetaMathlibExt.Complexity.NPComplete.CutCover

-- The statement, with its exact type.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cutCoverDec :=
  satDec_polyManyOneRed_cutCover

-- The same statement under the historical `Cslib.CookLevin` alias.
example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec cutCoverDec :=
  satDec_polyManyOneRed_cutCover

/-- The reduction is a polynomial-time map that sends accepted bit strings to accepted bit
strings and rejected ones to rejected ones. -/
theorem exists_reduction :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      (∀ x, Cslib.CookLevin.satDec x = true → cutCoverDec (f x) = true) ∧
      (∀ x, Cslib.CookLevin.satDec x = false → cutCoverDec (f x) = false) := by
  obtain ⟨f, hf, hx⟩ := satDec_polyManyOneRed_cutCover
  exact ⟨f, hf, fun x h => (hx x).symm.trans h, fun x h => (hx x).symm.trans h⟩

-- The empty graph needs no cuts, even when there are no vertices.
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.GraphColoring in
example : cutCoverDec (bitEncode ((0, [], 0) : GraphColoringInstance)) = true := by
  classical
  simp only [cutCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], 0, le_rfl, Fin.elim0, fun u => Fin.elim0 u⟩

example : Cslib.Complexity.NPComplete cutCoverDec := cutCover_npComplete

-- The reduction goes from an arbitrary problem in NP to CUT COVER.
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ Cslib.Complexity.NP) : Cslib.Complexity.PolyManyOneRed L cutCoverDec :=
  Cslib.Complexity.NPComplete.npHard cutCover_npComplete L hL

-- An NP-complete problem is in NP.
example : cutCoverDec ∈ Cslib.Complexity.NP :=
  Cslib.Complexity.NPComplete.mem_NP cutCover_npComplete

-- SAT reduces to CUT COVER, and CUT COVER reduces to itself, so the reductions compose.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cutCoverDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_cutCover
    (Cslib.Complexity.PolyManyOneRed.refl _)

end CSLibExtTest.Complexity.NPComplete.CutCover
