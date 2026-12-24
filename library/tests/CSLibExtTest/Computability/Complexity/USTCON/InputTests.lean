/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Input
public meta import CSLibExt.Computability.Complexity.USTCON.Input

/-! Tests for the position-level view of the USTCON input format. -/

namespace Cslib.Complexity.USTCON.Tests

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan

/-- A sample instance with three edges, one endpoint out of range. -/
private def i₀ : ℕ × List (ℕ × ℕ) × ℕ × ℕ := (3, [(0, 1), (1, 2), (5, 0)], 0, 2)

/-- Its encoding. -/
private def x₀ : List Bool := bitEncode i₀

#guard wellFormed x₀
#guard edgeCount x₀ = 3
#guard fieldVal x₀ (vertexCountSpan x₀) = 3
#guard fieldVal x₀ (sourceSpan x₀) = 0
#guard fieldVal x₀ (targetSpan x₀) = 2
#guard (List.range 3).map (fun j => (fieldVal x₀ (endpointSpan x₀ j false),
  fieldVal x₀ (endpointSpan x₀ j true))) = [(0, 1), (1, 2), (5, 0)]
#guard !fieldLt x₀ (endpointSpan x₀ 2 false) (vertexCountSpan x₀)
#guard fieldLt x₀ (endpointSpan x₀ 1 true) (vertexCountSpan x₀)
#guard fieldEq x₀ (endpointSpan x₀ 1 true) (targetSpan x₀)
#guard fieldEq x₀ (endpointSpan x₀ 0 true) (endpointSpan x₀ 1 false)

/-- Non-canonical numerals: `n` is written `[false]` and `t` is written `[false, true]`; both
decode to `2`. -/
private def x₁ : List Bool := delimit [false] ++ delimit [] ++ delimit [] ++ [false, true]

example : wellFormed x₁ = true := by decide
#guard bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x₁ = some (2, [], 0, 2)
#guard fieldEq x₁ (vertexCountSpan x₁) (targetSpan x₁)
#guard fieldLt x₁ (sourceSpan x₁) (targetSpan x₁)

-- A truncated block and the empty input are malformed.
example : wellFormed [true, false] = false := by decide
example : wellFormed [] = false := by decide

/-- All bitstrings of length `k`. -/
private def strings : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (strings k).flatMap fun l => [false :: l, true :: l]

/-- Brute-force agreement on one bitstring: `wellFormed` matches decoding, and the edge count,
values and comparisons of all slots match the decoded instance. -/
private def agrees (x : List Bool) : Bool :=
  match bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
  | none => !wellFormed x
  | some (n, E, s, t) =>
    let slots := [Slot.vertexCount, .source, .target] ++
      (List.range E.length).flatMap fun j => [Slot.endpoint j false, .endpoint j true]
    let i := (n, E, s, t)
    wellFormed x && edgeCount x == E.length &&
      slots.all fun r => fieldVal x (slotSpan x r) == r.val i &&
        slots.all fun r' =>
          (fieldEq x (slotSpan x r) (slotSpan x r') == (r.val i == r'.val i)) &&
            (fieldLt x (slotSpan x r) (slotSpan x r') == decide (r.val i < r'.val i))

#guard (List.range 13).all fun k => (strings k).all agrees

-- Edge remainders have stride 2, on any input.
#guard (List.range 4).all fun j =>
  (edgeRest (bitEncode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (3, [(0, 1), (1, 2)], 0, 2)) j).stride == 2
example (x : List Bool) (j : ℕ) : (edgeRest x j).stride = 2 := stride_edgeRest x j

end Cslib.Complexity.USTCON.Tests
