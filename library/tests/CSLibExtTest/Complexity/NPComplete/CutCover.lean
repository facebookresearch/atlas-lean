/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CutCover
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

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

/-- **CUT COVER is NP-hard.** Every problem in NP reduces to it, via SAT. -/
theorem cutCover_npHard (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L cutCoverDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL) satDec_polyManyOneRed_cutCover

/-- **CUT COVER is NP-complete.** -/
theorem cutCover_npComplete : Cslib.Complexity.NPComplete cutCoverDec :=
  Cslib.Complexity.NPComplete.mk cutCover_mem_NP cutCover_npHard

-- An NP-complete problem is in NP.
example : cutCoverDec ∈ Cslib.Complexity.NP :=
  Cslib.Complexity.NPComplete.mem_NP cutCover_npComplete

-- SAT reduces to CUT COVER, and CUT COVER reduces to itself, so the reductions compose.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cutCoverDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_cutCover
    (Cslib.Complexity.PolyManyOneRed.refl _)

end CSLibExtTest.Complexity.NPComplete.CutCover
