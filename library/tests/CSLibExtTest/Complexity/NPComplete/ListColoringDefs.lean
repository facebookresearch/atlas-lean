/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ListColoringDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ListColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ListColoringInstance) :
    listColoringDec (bitEncode i) = true ↔ WellFormed i ∧ ListColoringFeasible i := by
  simp [listColoringDec, bitDecode_bitEncode]

/-- One edge whose endpoints allow `{1}` and `{2}`: the colors `1, 2` differ, so the decision
problem accepts. -/
example : listColoringDec (bitEncode ((2, [(0, 1)], [[1],
    [2]]) : ListColoringInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], [[1], [2]]) : ListColoringInstance) :=
      by unfold WellFormed; decide
  have hf : ListColoringFeasible ((2, [(0, 1)], [[1], [2]]) : ListColoringInstance) := ⟨[1, 2],
      rfl, by decide,
    by decide⟩
  simp [listColoringDec, bitDecode_bitEncode, hw, hf]

/-- One edge whose endpoints both allow only `{1}` forces equal colors: the decision problem
rejects. -/
example : WellFormed ((2, [(0, 1)], [[1], [1]]) : ListColoringInstance) ∧
    listColoringDec (bitEncode ((2, [(0, 1)], [[1], [1]]) : ListColoringInstance)) = false := by
  have hf : ¬ ListColoringFeasible ((2, [(0, 1)], [[1], [1]]) : ListColoringInstance) := by
    rintro ⟨a, hlen, hmem, hne⟩
    have h0 := hmem 0 (by decide)
    have h1 := hmem 1 (by decide)
    have h01 := hne (0, 1) (by simp)
    match a, hlen with
    | [x, y], _ =>
      simp at h0 h1 h01
      omega
  exact ⟨by unfold WellFormed; decide, by simp [listColoringDec, bitDecode_bitEncode, hf]⟩

/-- An endpoint past the last vertex reads its color as `0`: with the list `{0}` the edge `0 5`
compares `0` with `0` and is infeasible. -/
example : ¬ ListColoringFeasible ((1, [(0, 5)], [[0]]) : ListColoringInstance) := by
  rintro ⟨a, hlen, hmem, hne⟩
  have h0 := hmem 0 (by decide)
  have h05 := hne (0, 5) (by simp)
  match a, hlen with
  | [x], _ =>
    simp at h0 h05
    omega

/-- With the list `{1}` the out-of-range edge `0 5` compares `1` with `0` and is feasible, but the
endpoint `5` is malformed: the decision problem rejects it. -/
example : ListColoringFeasible ((1, [(0, 5)], [[1]]) : ListColoringInstance) ∧
    listColoringDec (bitEncode ((1, [(0, 5)], [[1]]) : ListColoringInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 5)], [[1]]) : ListColoringInstance) :=
      by unfold WellFormed; decide
  exact ⟨⟨[1], rfl, by decide, by decide⟩, by simp [listColoringDec, bitDecode_bitEncode, hw]⟩

/-- One color list per vertex is required: an extra list is malformed, though the first list
serves the single vertex. -/
example : ListColoringFeasible ((1, [], [[1], [2]]) : ListColoringInstance) ∧
    ¬ WellFormed ((1, [], [[1], [2]]) : ListColoringInstance) :=
  ⟨⟨[1], rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : listColoringDec [true] = false := by
  have h : bitDecode (α := ListColoringInstance) [true] = none := rfl
  simp [listColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.ListColoring
