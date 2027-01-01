/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeLinkNPComplete

/-!
# PIPE LINK verifier tests

The loop on a three-by-five board starts at its crossing. In particular the last and first
steps, not just two consecutive steps in the interior of the walk, have to line up.
-/

namespace CSLibExtTest.Complexity.NPComplete.PipeLink

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.PipeLink

private abbrev board : PipeLinkInstance := [[0, 0, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 0, 0]]

private def cell (r c : ℕ) (hr : r < 3 := by decide) (hc : c < 5 := by decide) :
    Fin (rows board) × Fin (cols board) := (⟨r, hr⟩, ⟨c, hc⟩)

section

local instance instDecidableAdj : DecidableRel (Grid board).Adj := by
  intro v w
  exact decidable_of_iff
    (((v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val) ∧ v.2 = w.2) ∨
      ((v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val) ∧ v.1 = w.1))
    (by simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])

private def loop : (Grid board).Walk (cell 1 2) (cell 1 2) :=
  .cons (v := cell 0 2) (by decide) <|
  .cons (v := cell 0 1) (by decide) <|
  .cons (v := cell 0 0) (by decide) <|
  .cons (v := cell 1 0) (by decide) <|
  .cons (v := cell 2 0) (by decide) <|
  .cons (v := cell 2 1) (by decide) <|
  .cons (v := cell 1 1) (by decide) <|
  .cons (v := cell 1 2) (by decide) <|
  .cons (v := cell 1 3) (by decide) <|
  .cons (v := cell 0 3) (by decide) <|
  .cons (v := cell 0 4) (by decide) <|
  .cons (v := cell 1 4) (by decide) <|
  .cons (v := cell 2 4) (by decide) <|
  .cons (v := cell 2 3) (by decide) <|
  .cons (v := cell 2 2) (by decide) <|
  .cons (v := cell 1 2) (by decide) .nil

end

private theorem accepted : pipeLinkDec (bitEncode board) = true := by
  simp only [pipeLinkDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed rows cols piece; decide, _, loop, ⟨⟨by decide⟩, by intro h; cases h⟩,
    by decide, ?_, by decide⟩
  intro x w hx
  have h : ∀ y, piece board y ≠ 0 → y = cell 1 2 := by decide
  rw [h x hx]
  revert w
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, OpensToward]
  decide

/-- One verifier accepts the crossing loop with a short certificate and rejects a truncated
input for every certificate within its length bound. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode board).length ∧ R (bitEncode board, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, ht, hv⟩ := pipeLink_npComplete.1
  refine ⟨p, R, ht, (hv _).mp accepted, fun w hw => ?_⟩
  have hd : bitDecode (α := PipeLinkInstance) [true] = none := rfl
  have hn : pipeLinkDec [true] ≠ true := by simp [pipeLinkDec, hd]
  exact Bool.eq_false_iff.mpr fun h => hn ((hv _).mpr ⟨w, hw, h⟩)

/-- The reduction direction is from an arbitrary language in NP to PIPE LINK. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (h : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.CookLevin.PolyManyOneRed L pipeLinkDec :=
  pipeLink_npComplete.2 L h

end CSLibExtTest.Complexity.NPComplete.PipeLink
