/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PipeLinkDefs

namespace MetaMathlibExt.Complexity.NPComplete.PipeLink

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PipeLinkInstance) :
    pipeLinkDec (bitEncode i) = true ↔ WellFormed i ∧ PipeLinkFeasible i := by
  simp [pipeLinkDec, bitDecode_bitEncode]

/-- A `2 × 2` grid of blank squares. -/
private abbrev square : PipeLinkInstance := [[0, 0], [0, 0]]

/-- The cell `(r, c)` of `square`. -/
private def squareC (r c : ℕ) (hr : r < 2 := by decide) (hc : c < 2 := by decide) :
    Fin (rows square) × Fin (cols square) := (⟨r, hr⟩, ⟨c, hc⟩)

/-- The loop `(0, 0) → (0, 1) → (1, 1) → (1, 0) → (0, 0)` around the four cells of
`square`. -/
private def squareLoop : (Grid square).Walk (squareC 0 0) (squareC 0 0) :=
  .cons (v := squareC 0 1) (by simp [squareC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) <|
  .cons (v := squareC 1 1) (by simp [squareC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) <|
  .cons (v := squareC 1 0) (by simp [squareC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) <|
  .cons (v := squareC 0 0) (by simp [squareC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) .nil

/-- The loop around the four cells of `square` solves it. -/
private theorem square_feasible : PipeLinkFeasible square := by
  have hcyc : squareLoop.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff _ _).2
      ⟨(SimpleGraph.Walk.isPath_def _).2 (by decide), by decide⟩
  have hp : ∀ x, piece square x = 0 := by decide
  have hcount : ∀ v, squareLoop.support.tail.count v ≤ 1 := by decide
  exact ⟨_, squareLoop, hcyc.isCircuit, by decide, fun x _ h => absurd (hp x) h,
    fun dd _ _ => hcount _⟩

/-- A ragged grid: two rows, the second of length one. -/
private abbrev ragged : PipeLinkInstance := [[0, 0], [0]]

/-- The cell `(r, c)` of `ragged`. -/
private def raggedC (r c : ℕ) (hr : r < 2 := by decide) (hc : c < 2 := by decide) :
    Fin (rows ragged) × Fin (cols ragged) := (⟨r, hr⟩, ⟨c, hc⟩)

/-- The loop `(0, 0) → (0, 1) → (1, 1) → (1, 0) → (0, 0)` around the four cells of
`ragged`. -/
private def raggedLoop : (Grid ragged).Walk (raggedC 0 0) (raggedC 0 0) :=
  .cons (v := raggedC 0 1) (by simp [raggedC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) <|
  .cons (v := raggedC 1 1) (by simp [raggedC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) <|
  .cons (v := raggedC 1 0) (by simp [raggedC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) <|
  .cons (v := raggedC 0 0) (by simp [raggedC, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj]) .nil

/-- The loop around the four cells of `ragged` solves it. -/
private theorem ragged_feasible : PipeLinkFeasible ragged := by
  have hcyc : raggedLoop.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff _ _).2
      ⟨(SimpleGraph.Walk.isPath_def _).2 (by decide), by decide⟩
  have hp : ∀ x, piece ragged x = 0 := by decide
  have hcount : ∀ v, raggedLoop.support.tail.count v ≤ 1 := by decide
  exact ⟨_, raggedLoop, hcyc.isCircuit, by decide, fun x _ h => absurd (hp x) h,
    fun dd _ _ => hcount _⟩

/-- A `1 × 1` grid has no edge, so no closed walk is a circuit. -/
private theorem single_not_feasible : ¬ PipeLinkFeasible ([[0]] : PipeLinkInstance) := by
  rintro ⟨u, c, hc, -⟩
  have hr : ∀ x : Fin (rows ([[0]] : PipeLinkInstance)), (x : ℕ) = 0 := fun x => by
    have := x.isLt
    change (x : ℕ) < 1 at this
    omega
  have hc' : ∀ x : Fin (cols ([[0]] : PipeLinkInstance)), (x : ℕ) = 0 := fun x => by
    have := x.isLt
    change (x : ℕ) < 1 at this
    omega
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ v _ h p =>
    rw [SimpleGraph.boxProd_adj] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [SimpleGraph.pathGraph_adj] at h1
    · rw [hr u.1, hr v.1] at h1
      omega
    · rw [hc' u.2, hc' v.2] at h1
      omega

/-- The decision problem accepts the `2 × 2` blank grid: the loop around it. -/
example : pipeLinkDec (bitEncode square) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed rows cols piece; decide, square_feasible⟩

/-- It rejects the `1 × 1` blank grid, a well-formed instance with no loop. -/
example : WellFormed ([[0]] : PipeLinkInstance) ∧
    pipeLinkDec (bitEncode ([[0]] : PipeLinkInstance)) = false :=
  ⟨by unfold WellFormed rows cols piece; decide, by
    simp [pipeLinkDec, bitDecode_bitEncode, single_not_feasible]⟩

/-- It rejects a ragged grid: the missing square reads as blank, so the loop around the four
squares solves it, and only the row-length check rejects it. -/
example : PipeLinkFeasible ragged ∧ pipeLinkDec (bitEncode ragged) = false := by
  have hw : ¬ WellFormed ragged := by unfold WellFormed rows cols piece; decide
  exact ⟨ragged_feasible, by simp [pipeLinkDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a piece code above `7`. -/
example : ¬ WellFormed ([[8]] : PipeLinkInstance) := by
  unfold WellFormed rows cols piece; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pipeLinkDec [true] = false := by
  have h : bitDecode (α := PipeLinkInstance) [true] = none := rfl
  simp [pipeLinkDec, h]

end MetaMathlibExt.Complexity.NPComplete.PipeLink
