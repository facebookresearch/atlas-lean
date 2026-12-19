/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.YetAnotherPebbleGameOnePersonDefs

namespace MetaMathlibExt.Complexity.NPComplete.YetAnotherPebbleGameOnePerson

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts the encoding of an instance exactly when the instance is well
formed and feasible. -/
example (i : YetAnotherPebbleGameOnePersonInstance) :
    yetAnotherPebbleGameOnePersonDec (bitEncode i) = true ↔
      WellFormed i ∧ YetAnotherPebbleGameOnePersonFeasible i := by
  simp [yetAnotherPebbleGameOnePersonDec, bitDecode_bitEncode]

private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := YetAnotherPebbleGameOnePersonInstance) bits = none) :
    yetAnotherPebbleGameOnePersonDec bits = false := by
  simp [yetAnotherPebbleGameOnePersonDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : yetAnotherPebbleGameOnePersonDec [true] = false :=
  rejects_undecodable [true] rfl

private theorem rejects_malformed (i : YetAnotherPebbleGameOnePersonInstance)
    (h : ¬ WellFormed i) :
    yetAnotherPebbleGameOnePersonDec (bitEncode i) = false := by
  simp [yetAnotherPebbleGameOnePersonDec, bitDecode_bitEncode, h]

/-- The arcs `0 → 1 → 0` form a cycle, so the instance is malformed. -/
private theorem cyclic_not_wellFormed : ¬ WellFormed (2, [(0, 1), (1, 0)], 0, [0], []) := by
  intro h
  exact h.2.1 0 (.head (b := 1) (by decide) (.single (by decide)))

example :
    yetAnotherPebbleGameOnePersonDec
      (bitEncode ((2, [(0, 1), (1, 0)], 0, [0], []) : YetAnotherPebbleGameOnePersonInstance)) =
      false :=
  rejects_malformed _ cyclic_not_wellFormed

/-- A goal that starts with a pebble is reached with no move. -/
example : YetAnotherPebbleGameOnePersonFeasible (1, [], 0, [0], []) :=
  ⟨_, .refl, by decide⟩

/-- The rule `(0, 1, 2)` moves the pebble on `0` to the goal `2` in one step. -/
example :
    YetAnotherPebbleGameOnePersonFeasible (3, [(0, 2), (1, 2)], 2, [0, 1], [(0, 1, 2)]) :=
  ⟨insert 2 (([0, 1] : List ℕ).toFinset.erase 0),
    .single ⟨(0, 1, 2), by simp, by decide, by decide, by decide, rfl⟩, by decide⟩

/-- Without rules no pebble moves, and the goal `2` starts without a pebble. -/
example : ¬ YetAnotherPebbleGameOnePersonFeasible (3, [(0, 2), (1, 2)], 2, [0, 1], []) := by
  rintro ⟨C, hC, h2⟩
  cases hC with
  | refl => exact absurd h2 (by decide)
  | tail _ hm =>
    obtain ⟨r, hr, -⟩ := hm
    simp at hr

end MetaMathlibExt.Complexity.NPComplete.YetAnotherPebbleGameOnePerson
