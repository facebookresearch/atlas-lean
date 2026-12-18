/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathWithForbiddenPairsOfArcsDefs

namespace MetaMathlibExt.Complexity.NPComplete.PathWithForbiddenPairsOfArcs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PathWithForbiddenPairsOfArcsInstance) :
    pathWithForbiddenPairsOfArcsDec (bitEncode i) = true ↔ WellFormed i ∧ PathWithForbiddenPairsOfArcsFeasible i := by
  simp [pathWithForbiddenPairsOfArcsDec, bitDecode_bitEncode]

/-- The path `0 → 1` uses the one arc. -/
example :
    pathWithForbiddenPairsOfArcsDec
        (bitEncode ((2, [(0, 1)], 0, 1, []) : PathWithForbiddenPairsOfArcsInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [0, 1], rfl, rfl, by simp, by simp, by simp⟩

/-- With no arcs, no path leads from `0` to `1`. -/
example :
    WellFormed ((2, [], 0, 1, []) : PathWithForbiddenPairsOfArcsInstance) ∧
      pathWithForbiddenPairsOfArcsDec
        (bitEncode ((2, [], 0, 1, []) : PathWithForbiddenPairsOfArcsInstance)) = false := by
  have hf : ¬ PathWithForbiddenPairsOfArcsFeasible
      ((2, [], 0, 1, []) : PathWithForbiddenPairsOfArcsInstance) := by
    rintro ⟨p, hh, hl, hc, -⟩
    match p with
    | [] => simp at hh
    | [a] => simp at hh hl; omega
    | _ :: _ :: _ => simp at hc
  exact ⟨by unfold WellFormed; decide,
    by simp [pathWithForbiddenPairsOfArcsDec, bitDecode_bitEncode, hf]⟩

/-- A forbidden pair naming the missing arc `1 → 0` is malformed, although the path `0 → 1`
avoids it. -/
example :
    PathWithForbiddenPairsOfArcsFeasible
        ((2, [(0, 1)], 0, 1, [((0, 1), (1, 0))]) : PathWithForbiddenPairsOfArcsInstance) ∧
      pathWithForbiddenPairsOfArcsDec (bitEncode
        ((2, [(0, 1)], 0, 1, [((0, 1), (1, 0))]) : PathWithForbiddenPairsOfArcsInstance)) =
          false := by
  have hw : ¬ WellFormed
      ((2, [(0, 1)], 0, 1, [((0, 1), (1, 0))]) : PathWithForbiddenPairsOfArcsInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0, 1], rfl, rfl, by simp, by simp, by simp⟩,
    by simp [pathWithForbiddenPairsOfArcsDec, bitDecode_bitEncode, hw]⟩

/-- A path using both arcs of a forbidden pair is not a solution. -/
example :
    ¬ ∀ c ∈ ([((0, 1), (1, 2))] : List ((ℕ × ℕ) × (ℕ × ℕ))),
      c.1 ∈ [0, 1, 2].zip [1, 2] → c.2 ∈ [0, 1, 2].zip [1, 2] → c.1 = c.2 := by
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pathWithForbiddenPairsOfArcsDec [true] = false := by
  have h : bitDecode (α := PathWithForbiddenPairsOfArcsInstance) [true] = none := rfl
  simp [pathWithForbiddenPairsOfArcsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathWithForbiddenPairsOfArcs
