/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathOrderableGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PathOrderableGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathOrderableGraphRecognitionInstance) :
    pathOrderableGraphRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧
        PathOrderableGraphRecognitionFeasible i := by
  simp [pathOrderableGraphRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PathOrderableGraphRecognitionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- In the triangle every two distinct vertices are adjacent, so the identity ordering meets no
non-adjacent pair: the decision problem accepts. -/
example : pathOrderableGraphRecognitionDec (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : PathOrderableGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0,
      2)]) : PathOrderableGraphRecognitionInstance) := by unfold WellFormed; decide
  have hf : PathOrderableGraphRecognitionFeasible ((3, [(0, 1), (1, 2), (0,
      2)]) : PathOrderableGraphRecognitionInstance) := by
    refine ⟨Equiv.refl _, fun u w x huw hwx hux => absurd ?_ hux⟩
    have hne : u ≠ x := fun e => by subst e; exact absurd (huw.trans hwx) (lt_irrefl _)
    rw [graph_adj]
    fin_cases u <;> fin_cases x <;> simp_all
  simp [pathOrderableGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- With no edges, two distinct vertices are joined by no path, so every ordering is a path
ordering: the decision problem accepts the edgeless graph. -/
example : pathOrderableGraphRecognitionDec (bitEncode ((3,
    []) : PathOrderableGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((3, []) : PathOrderableGraphRecognitionInstance) :=
      by unfold WellFormed; decide
  have hf : PathOrderableGraphRecognitionFeasible ((3,
      []) : PathOrderableGraphRecognitionInstance) := by
    refine ⟨Equiv.refl _, fun u w x huw hwx _ p _ => ?_⟩
    cases p with
    | nil => exact absurd (huw.trans hwx) (lt_irrefl _)
    | cons h _ => simp [graph_adj] at h
  simp [pathOrderableGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` plus the isolated vertex `3`. -/
private abbrev pathPlus : PathOrderableGraphRecognitionInstance := (4, [(0, 1), (1, 2)])

/-- The ordering `0, 3, 2, 1` is not a path ordering of the path plus an isolated vertex: `3` lies
between the non-adjacent `0` and `2` but sees no vertex of the path `0, 1, 2`. -/
example : ¬ IsPathOrdering (Graph pathPlus) (Equiv.swap 1 3) := by
  have a01 : (Graph pathPlus).Adj 0 1 := (graph_adj _ _ _).2 (by decide)
  have a12 : (Graph pathPlus).Adj 1 2 := (graph_adj _ _ _).2 (by decide)
  intro h
  obtain ⟨y, hy, hadj⟩ := h 0 3 2 (by decide) (by decide) (by rw [graph_adj]; decide)
    (.cons a01 (.cons a12 .nil)) (by rw [SimpleGraph.Walk.isPath_def]; simp)
  rw [graph_adj] at hadj
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> simp at hadj

/-- A repeated edge is malformed, though the graph is still the triangle: the decision problem
rejects it. -/
example : pathOrderableGraphRecognitionDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2), (0,
    1)]) : PathOrderableGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2), (0,
      1)]) : PathOrderableGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [pathOrderableGraphRecognitionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathOrderableGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := PathOrderableGraphRecognitionInstance) [true] = none := rfl
  simp [pathOrderableGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathOrderableGraphRecognition
