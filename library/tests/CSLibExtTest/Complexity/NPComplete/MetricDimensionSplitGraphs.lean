/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MetricDimensionSplitGraphs
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! # Split metric dimension: reduction type, malformed input and boundary budgets -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MetricDimension (MetricDimensionInstance)
open MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec metricDimensionSplitGraphsDec :=
  satDec_polyManyOneRed_metricDimensionSplitGraphs

example : metricDimensionSplitGraphsDec [] = false := rfl

example : metricDimensionSplitGraphsDec (bitEncode ((1, [], 0) : MetricDimensionInstance)) =
    false := by
  simp [metricDimensionSplitGraphsDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.MetricDimension.WellFormed]

-- The empty set resolves the singleton graph, but the budget must still be positive.
example : metricDimensionSplitGraphsDec (bitEncode ((1, [], 1) : MetricDimensionInstance)) =
    true := by
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨.nil, by simp⟩, ?_, by decide, le_rfl⟩, ∅, by simp, ?_⟩, ∅, by simp, ?_⟩
  · exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  · intro u _ v _ h; exact (h (Subsingleton.elim _ _)).elim
  · intro u v h; exact (h (Subsingleton.elim _ _)).elim

-- With no input vertices the anchor pairs alone resolve the graph.
example : metricDimensionSplitGraphsDec
    (bitEncode (target (bitEncode ([] : List (ℕ × ℕ))) 0 0)) = true := by
  apply (correct (n := 0) (bs := []) (k := 0) rfl le_rfl).mp
  exact ⟨∅, rfl, fun i => Fin.elim0 i⟩

-- With one edge, the fourteen mandatory landmarks alone cannot separate its two copies.
example : metricDimensionSplitGraphsDec
    (bitEncode (target (bitEncode ([(0, 1)] : List (ℕ × ℕ))) 2 0)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨C, hC, hc⟩ := (correct (n := 2) (bs := [true]) (k := 0) rfl (by decide)).mpr h
  have ha := hc (v := 0) (w := 1) ⟨by decide, rfl⟩
  simp [Finset.card_eq_zero.mp hC] at ha
