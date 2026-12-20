/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (K : ℕ) (i : L21LabelingFixedSpanInstance) :
    l21LabelingFixedSpanDec K (bitEncode i) = true ↔ WellFormed i ∧
        L21LabelingFixedSpanFeasible K i := by
  simp [l21LabelingFixedSpanDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : L21LabelingFixedSpanInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The path `0 - 1 - 2`. -/
private abbrev path : L21LabelingFixedSpanInstance := (3, [(0, 1), (1, 2)])

/-- The labels `1, 3, 0` are two apart on edges and distinct at distance two: the span-3 problem
accepts the path. -/
example : l21LabelingFixedSpanDec 3 (bitEncode path) = true := by
  let : DecidableRel (Graph path).Adj := fun u v => decidable_of_iff _ (graph_adj path u v).symm
  have hw : WellFormed path := by unfold WellFormed; decide
  have hf : L21LabelingFixedSpanFeasible 3 path := ⟨![1, 3, 0], by unfold IsL21Labeling; decide⟩
  simp [l21LabelingFixedSpanDec, bitDecode_bitEncode, hw, hf]

/-- With labels `0, 1, 2` both edges need `{0, 2}`, which puts equal labels on the ends at distance
two: the span-2 problem rejects the path. -/
example : WellFormed path ∧ l21LabelingFixedSpanDec 2 (bitEncode path) = false := by
  let : DecidableRel (Graph path).Adj := fun u v => decidable_of_iff _ (graph_adj path u v).symm
  have hf : ¬ L21LabelingFixedSpanFeasible 2 path := by
    unfold L21LabelingFixedSpanFeasible IsL21Labeling
    decide
  exact ⟨by unfold WellFormed; decide, by simp [l21LabelingFixedSpanDec, bitDecode_bitEncode, hf]⟩

/-- Without the distance-two condition, `0, 2, 0` would label the path within span `2`: only that
condition rejects it. -/
example : ∀ u v : Fin 3, (Graph path).Adj u v → ((![0, 2, 0] : Fin 3 → Fin 3) u : ℕ) + 2 ≤
    (![0, 2, 0] : Fin 3 → Fin 3) v ∨ ((![0, 2, 0] : Fin 3 → Fin 3) v : ℕ) + 2 ≤
      (![0, 2, 0] : Fin 3 → Fin 3) u := by
  let : DecidableRel (Graph path).Adj := fun u v => decidable_of_iff _ (graph_adj path u v).symm
  decide

/-- One edge with labels `0, 2` has span `2`: accepted. -/
example : l21LabelingFixedSpanDec 2 (bitEncode ((2, [(0,
    1)]) : L21LabelingFixedSpanInstance)) = true := by
  let : DecidableRel (Graph ((2, [(0, 1)]) : L21LabelingFixedSpanInstance)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj _ u v).symm
  have hw : WellFormed ((2, [(0, 1)]) : L21LabelingFixedSpanInstance) :=
      by unfold WellFormed; decide
  have hf : L21LabelingFixedSpanFeasible 2 ((2, [(0, 1)]) : L21LabelingFixedSpanInstance) :=
    ⟨![0, 2], by unfold IsL21Labeling; decide⟩
  simp [l21LabelingFixedSpanDec, bitDecode_bitEncode, hw, hf]

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(0, 0)]) : L21LabelingFixedSpanInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : l21LabelingFixedSpanDec 3 [true] = false := by
  have h : bitDecode (α := L21LabelingFixedSpanInstance) [true] = none := rfl
  simp [l21LabelingFixedSpanDec, h]

end MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan
