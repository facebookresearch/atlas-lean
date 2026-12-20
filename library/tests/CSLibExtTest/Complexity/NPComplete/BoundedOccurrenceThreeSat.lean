/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

/-!
# 3-SAT WITH BOUNDED OCCURRENCES belongs to NP: tests

The theorem in the form stated for the problem; the occurrence check on formulas where a variable
occurs four and five times; and a raw input that writes one variable in two ways, which decode to
the same number and which the check counts together.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedOccurrenceThreeSat

open MetaMathlibExt.BitstringEncoding Computability Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

-- The theorem, in the form stated for the problem.
example : boundedOccurrenceThreeSatDec ∈ Cslib.Complexity.NP :=
  boundedOccurrenceThreeSat_mem_NP

-- The occurrence check on an input whose formula part decodes to `φ`.
private theorem occCheck_of_decode {p r : List Bool} {φ : CNF} (h : bitDecode r = some φ) :
    occCheck (delimit p ++ r) =
      decide (∀ a ∈ φ.flatten, (φ.flatten.filter fun l => l.1 == a.1).length ≤ 4) := by
  rw [occCheck, undelimit_delimit, Option.isSome_some, Bool.true_and, varCodes_eq h,
    countCheck_codes]

-- `x₀` occurs four times and `x₁` twice: the check passes.
example : occCheck (delimit (encodeNat 2) ++
    bitEncode ([[(0, true), (0, true), (1, false)], [(0, false), (0, true), (1, true)]] : CNF)) =
      true := by
  rw [occCheck_of_decode (bitDecode_bitEncode _)]
  decide

-- `x₀` occurs five times: the check fails.
example : occCheck (delimit (encodeNat 2) ++
    bitEncode ([[(0, true), (0, true), (0, false)], [(0, false), (0, true), (1, true)]] : CNF)) =
      false := by
  rw [occCheck_of_decode (bitDecode_bitEncode _)]
  decide

-- The raw code of a literal whose variable is written as the bits `q`.
private def rawLit (q : List Bool) (b : Bool) : List Bool := delimit q ++ [b]

-- The raw code of a clause of three literals.
private def rawClause (a b c : List Bool) : List Bool := delimit a ++ delimit b ++ delimit c

-- The variable `2` written as `[false, true]`, its canonical code, and as `[false]`; both decode
-- to `2`.
private def rawFormula : List Bool :=
  delimit (rawClause (rawLit [false, true] true) (rawLit [false] true) (rawLit [false] false)) ++
    delimit (rawClause (rawLit [false, true] false) (rawLit [false] true) (rawLit [true] true))

example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by decide

private theorem decode_rawFormula : bitDecode (α := CNF) rawFormula =
    some [[(2, true), (2, true), (2, false)], [(2, false), (2, true), (1, true)]] := by
  decide +kernel

-- The five occurrences of `2` are counted together, so the check fails, although neither way of
-- writing `2` occurs five times.
example : occCheck (delimit (encodeNat 3) ++ rawFormula) = false := by
  rw [occCheck_of_decode decode_rawFormula]
  decide

-- So the problem rejects this input: its clauses have three literals each, all with variables
-- below `3`, but the variable `2` occurs five times.
example : boundedOccurrenceThreeSatDec (delimit (encodeNat 3) ++ rawFormula) = false := by
  rw [dec_eq, occCheck_of_decode decode_rawFormula]
  simp

end CSLibExtTest.Complexity.NPComplete.BoundedOccurrenceThreeSat
