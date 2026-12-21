/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ProbeTwoTwoGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ProbeTwoTwoGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ProbeTwoTwoGraphRecognitionInstance) :
    probeTwoTwoGraphRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧
        ProbeTwoTwoGraphRecognitionFeasible i := by
  simp [probeTwoTwoGraphRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : ProbeTwoTwoGraphRecognitionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle is one clique (label `2`), so it is a `(2,2)`-graph, and with no non-probes a probe
`(2,2)`-graph: the decision problem accepts. -/
example : probeTwoTwoGraphRecognitionDec (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : ProbeTwoTwoGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : ProbeTwoTwoGraphRecognitionInstance) :=
      by unfold WellFormed; decide
  have hf : ProbeTwoTwoGraphRecognitionFeasible ((3, [(0, 1), (1, 2), (0,
      2)]) : ProbeTwoTwoGraphRecognitionInstance) := by
    refine ⟨∅, by simp, _, le_rfl, fun u v h => Or.inl h, fun _ => 2, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
    · intro x hx
      simp at hx
    · intro x _ y _ hxy
      rw [graph_adj]
      fin_cases x <;> fin_cases y <;> simp_all
    · intro x hx
      simp at hx
  simp [probeTwoTwoGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is a `(2,2)`-graph with independent sets `{0, 2}` and `{1}`. -/
example : IsTwoTwoGraph (Graph ((3, [(0, 1), (1, 2)]) : ProbeTwoTwoGraphRecognitionInstance)) := by
  refine ⟨![0, 1, 0], ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy h
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [graph_adj] at h
    fin_cases x <;> fin_cases y <;> simp_all
  · intro x hx y hy hxy h
    simp only [Set.mem_ofPred_eq] at hx hy
    fin_cases x <;> fin_cases y <;> simp_all
  · intro x hx
    fin_cases x <;> simp at hx
  · intro x hx
    fin_cases x <;> simp at hx

/-- A label set must be independent: labelling both ends of an edge `0` fails. -/
example : ¬ (Graph ((2, [(0,
    1)]) : ProbeTwoTwoGraphRecognitionInstance)).IsIndepSet {v | (fun _ => (0 : Fin 4)) v = 0} := by
  intro h
  exact h (x := 0) rfl (y := 1) rfl (by decide) ((graph_adj _ _ _).2 (by decide))

/-- Non-probes must be independent: in the edge both ends cannot be non-probes. -/
example : ¬ (Graph ((2, [(0, 1)]) : ProbeTwoTwoGraphRecognitionInstance)).IsIndepSet Set.univ :=
    fun h =>
  h (Set.mem_univ 0) (Set.mem_univ 1) (by decide) ((graph_adj _ _ _).2 (by decide))

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(0, 0)]) : ProbeTwoTwoGraphRecognitionInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : probeTwoTwoGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := ProbeTwoTwoGraphRecognitionInstance) [true] = none := rfl
  simp [probeTwoTwoGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ProbeTwoTwoGraphRecognition
