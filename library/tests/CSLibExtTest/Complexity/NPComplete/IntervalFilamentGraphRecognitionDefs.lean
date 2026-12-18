/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognitionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntervalFilamentGraphRecognitionInstance) :
    intervalFilamentGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ IntervalFilamentGraphRecognitionFeasible i := by
  simp [intervalFilamentGraphRecognitionDec, bitDecode_bitEncode]

/-- Any graph on two vertices whose two vertices are adjacent is represented by two zero
filaments over `[0, 1]`, which meet. -/
private theorem two_zero_filaments (E : List (ℕ × ℕ)) (h : (Graph (2, E)).Adj 0 1) :
    IntervalFilamentGraphRecognitionFeasible (2, E) := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ _ => 0,
    fun _ => ⟨one_pos, continuousOn_const, fun _ _ => le_rfl, rfl, rfl⟩, ?_⟩
  intro u v huv
  have hx : ∃ x ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Icc 0 1, (0 : ℝ) = 0 := ⟨0, by simp, rfl⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact iff_of_true h hx
  · exact iff_of_true h.symm hx
  · exact absurd rfl huv

/-- The edge on two vertices is an interval filament graph. -/
private theorem edge_feasible : IntervalFilamentGraphRecognitionFeasible (2, [(0, 1)]) :=
  two_zero_filaments _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

/-- The decision problem accepts the edge on two vertices. -/
example : intervalFilamentGraphRecognitionDec (bitEncode (2, [(0, 1)])) = true := by
  have hw : WellFormed (2, [(0, 1)]) := by unfold WellFormed; decide
  simp [intervalFilamentGraphRecognitionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Two non-adjacent vertices are represented by filaments over the disjoint intervals
`[0, 1]` and `[2, 3]`. -/
private theorem pair_feasible :
    IntervalFilamentGraphRecognitionFeasible
      ((2, []) : IntervalFilamentGraphRecognitionInstance) := by
  refine ⟨fun v => if v = 0 then 0 else 2, fun v => if v = 0 then 1 else 3, fun _ _ => 0,
    fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v <;> norm_num [continuousOn_const]
  · have hnadj : ¬ (Graph ((2, []) : IntervalFilamentGraphRecognitionInstance)).Adj u v := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    refine iff_of_false hnadj ?_
    rintro ⟨x, ⟨⟨hu1, hu2⟩, hv1, hv2⟩, -⟩
    fin_cases u <;> fin_cases v
    · exact huv rfl
    · simp at hu2 hv1; linarith
    · simp at hu1 hv2; linarith
    · exact huv rfl

/-- The decision problem accepts two non-adjacent vertices. -/
example : intervalFilamentGraphRecognitionDec
    (bitEncode ((2, []) : IntervalFilamentGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, []) : IntervalFilamentGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [intervalFilamentGraphRecognitionDec, bitDecode_bitEncode, hw, pair_feasible]

/-- An edge listed in both directions draws the same graph, so feasibility alone holds. -/
private theorem doubled_feasible :
    IntervalFilamentGraphRecognitionFeasible (2, [(0, 1), (1, 0)]) :=
  two_zero_filaments _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

/-- Well-formedness rejects the doubled edge, and so does the decision problem. -/
example : ¬ WellFormed (2, [(0, 1), (1, 0)]) ∧
    intervalFilamentGraphRecognitionDec (bitEncode (2, [(0, 1), (1, 0)])) = false := by
  have hw : ¬ WellFormed (2, [(0, 1), (1, 0)]) := by unfold WellFormed; decide
  exact ⟨hw, by simp [intervalFilamentGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop, and an endpoint out of range. -/
example : ¬ WellFormed (2, [(1, 1)]) ∧ ¬ WellFormed (2, [(0, 2)]) := by
  constructor <;> (unfold WellFormed; decide)

/-- A filament must lie over an interval of positive length. -/
example (G : SimpleGraph (Fin 1)) (f : Fin 1 → ℝ → ℝ) :
    ¬ IsIntervalFilamentRepresentation G (fun _ => 0) (fun _ => 0) f :=
  fun h => lt_irrefl _ (h.1 0).1

/-- A lone continuation bit is a truncated instance encoding. -/
example : intervalFilamentGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := IntervalFilamentGraphRecognitionInstance) [true] = none := rfl
  simp [intervalFilamentGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
