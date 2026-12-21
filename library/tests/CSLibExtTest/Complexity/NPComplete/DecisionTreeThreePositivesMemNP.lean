/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesMemNP

/-! # Decision table verifier tests -/

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open DecisionTree (DecisionTreeInstance)

example : decisionTreeThreePositivesDec ∈ Cslib.Complexity.NP :=
  decisionTreeThreePositives_mem_NP

private theorem accepts_iff (i : DecisionTreeInstance) (w : List Row) :
    verify (bitEncode i, bitEncode w) ↔ Valid i w := by
  simp [verify, check_iff (bitDecode_bitEncode i) (bitDecode_bitEncode w)]

-- A single object needs no test, even though its count is encoded in binary.
example : verify (bitEncode ((1, [], 1) : DecisionTreeInstance),
    bitEncode ([([0], [])] : List Row)) := by
  rw [accepts_iff]
  simp [Valid, Step, WellFormed, DecisionTree.WellFormed]

private def split : DecisionTreeInstance := (2, [[false, true]], 2)

-- Exact budget, with the root between its children in table order.
example : verify (bitEncode split,
    bitEncode ([([0], []), ([0, 1], [0, 0]), ([1], [])] : List Row)) := by
  rw [accepts_iff]
  unfold Valid Step WellFormed DecisionTree.WellFormed split
  decide

-- The two leaves cannot justify a parent that pays only one unit.
example : ¬verify (bitEncode split,
    bitEncode ([([0, 1], [0]), ([0], []), ([1], [])] : List Row)) := by
  rw [accepts_iff]
  unfold Valid Step WellFormed DecisionTree.WellFormed split
  decide

-- The split and its budget are consistent, but the root repeats 0 instead of covering 2.
example : ¬verify (bitEncode ((3, [[false, true, false]], 3) : DecisionTreeInstance),
    bitEncode ([([0, 0, 1], [0, 0, 0]), ([0], []), ([1], [])] : List Row)) := by
  rw [accepts_iff]
  unfold Valid Step WellFormed DecisionTree.WellFormed
  decide

-- Even an unused test with four positives invalidates every table.
example (w : List Row) : ¬verify (bitEncode ((4, [[true, true, true, true]], 8) :
    DecisionTreeInstance), bitEncode w) := by
  rw [accepts_iff]
  rintro ⟨hw, -⟩
  exact absurd (hw.2 [true, true, true, true] (by simp)) (by decide)

-- A trailing continuation bit is not a certificate.
example (i : DecisionTreeInstance) : verify (bitEncode i, [true]) = false := by
  have h : MetaMathlibExt.BitstringEncoding.bitDecode (α := List Row) [true] = none := rfl
  simp [verify, h]

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
