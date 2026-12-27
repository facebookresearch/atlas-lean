/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BitstringSpan.Number
public meta import CSLibExt.Computability.Complexity.BitstringSpan.Number

/-! Tests for spans of a bitstring and the comparison of numerals stored in them. -/

namespace Cslib.Complexity.BitstringSpan.Tests

open MetaMathlibExt.BitstringEncoding

-- Block scans: `delimit [true, false] = [true, true, true, false, false]`.
#guard blockLen? [true, true, true, false, false, true] (Span.whole [true, true, true, false,
  false, true]) = some 2
#guard blockLen? [true, true] (Span.whole [true, true]) = none
#guard blockLen? [] (Span.whole []) = none
#guard payload [true, true, true, false, false] (Span.whole [true, true, true, false, false]) =
  ⟨1, 2, 2⟩
#guard rest [true, true, true, false, false] (Span.whole [true, true, true, false, false]) =
  ⟨5, 1, 0⟩

/-- All bitstrings of length `k`. -/
private def strings : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (strings k).flatMap fun l => [false :: l, true :: l]

/-- Values and comparisons of the numerals `a` and `b`, stored as adjacent stride-`1` spans of
`a ++ b`, agree with `decodeNat`. -/
private def check (a b : List Bool) : Bool :=
  let x := a ++ b
  let f : Span := ⟨0, 1, a.length⟩
  let g : Span := ⟨a.length, 1, b.length⟩
  fieldVal x f == Computability.decodeNat a && fieldVal x g == Computability.decodeNat b &&
    fieldEq x f g == (Computability.decodeNat a == Computability.decodeNat b) &&
    fieldLt x f g == decide (Computability.decodeNat a < Computability.decodeNat b)

-- Values and comparisons agree with `decodeNat` on all pairs of numerals of length at most 5,
-- non-canonical ones (trailing `false`) included.
#guard (List.range 6).all fun i => (List.range 6).all fun j =>
  (strings i).all fun a => (strings j).all fun b => check a b

-- Spans are equal when their start, stride and length are.
example (f g : Span) (h1 : f.start = g.start) (h2 : f.stride = g.stride) (h3 : f.len = g.len) :
    f = g :=
  Span.ext h1 h2 h3

end Cslib.Complexity.BitstringSpan.Tests
