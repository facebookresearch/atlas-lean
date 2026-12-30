/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PossibleWinnerBordaMemNP

/-! # Tests for the membership of POSSIBLE WINNER for Borda in NP -/

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

example : possibleWinnerBordaDec ∈ MetaMathlibExt.ComplexityTheory.NP := possibleWinnerBorda_mem_NP

-- Three alternatives and two voters, the second of whom prefers `1` to `2`.
private abbrev two : PossibleWinnerBordaInstance := ([0, 1, 2], [[], [(1, 2)]], 0)

-- `0` gets four points, `1` gets two and `2` none.
example : [0, 1, 2].map (score two.1 [[0, 1, 2], [0, 1, 2]]) = [4, 2, 0] := by decide

example : check (two, [[0, 1, 2], [0, 1, 2]]) = true := by decide

-- A tie at the top is not enough.
example : check (two, [[0, 1, 2], [1, 0, 2]]) = false := by decide

-- The second ranking puts `2` before `1`, against the pair of its voter.
example : check (two, [[0, 1, 2], [0, 2, 1]]) = false := by decide

-- A ranking is missing, one is left over, or one is not a ranking of the alternatives.
example : check (two, [[0, 1, 2]]) = false := by decide

example : check (two, [[0, 1, 2], [0, 1, 2], [0, 1, 2]]) = false := by decide

example : check (two, [[0, 1, 2], [0, 1]]) = false := by decide

example : check (two, [[0, 1, 1], [0, 1, 2]]) = false := by decide

-- With no voter, `0` wins alone only when it is the only alternative.
example : check (([0], [], 0), []) = true := by decide

example : check (([0, 1], [], 0), []) = false := by decide

-- Malformed instances: a repeated alternative, an unlisted one as the winner or in a pair, and
-- pairs that are not irreflexive or not transitive.
example : instanceOK ([0, 0], [], 0) = false := by decide

example : instanceOK ([0, 1], [], 2) = false := by decide

example : instanceOK ([0, 1], [[(0, 2)]], 0) = false := by decide

example : instanceOK ([0, 1], [[(1, 1)]], 0) = false := by decide

example : instanceOK ([0, 1], [[(0, 1), (1, 0)]], 0) = false := by decide

example : instanceOK ([0, 1, 2], [[(0, 1), (1, 2)]], 0) = false := by decide

example : instanceOK ([0, 1, 2], [[(0, 1), (1, 2), (0, 2)]], 0) = true := by decide

-- The verifier on bit strings accepts the certificate above and rejects the tie, a certificate
-- that does not decode and an instance that does not decode.
example : verify (bitEncode two, bitEncode [[0, 1, 2], [0, 1, 2]]) = true :=
  verify_iff.mpr ⟨_, _, bitDecode_bitEncode _, bitDecode_bitEncode _, by decide⟩

example : verify (bitEncode two, bitEncode [[0, 1, 2], [1, 0, 2]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff]
  rintro ⟨i, P, hi, hP, h⟩
  rw [bitDecode_bitEncode, Option.some.injEq] at hi hP
  subst hi hP
  exact absurd h (by decide)

example : verify (bitEncode two, [true]) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff]
  rintro ⟨_, P, -, hP, -⟩
  exact absurd hP (by rw [show bitDecode (α := List (List ℕ)) [true] = none from rfl]; simp)

example (w : List Bool) : verify ([true], w) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff]
  rintro ⟨i, _, hi, -⟩
  exact absurd hi (by
    rw [show bitDecode (α := PossibleWinnerBordaInstance) [true] = none from rfl]; simp)

-- An accepted certificate settles the instance.
example : possibleWinnerBordaDec (bitEncode two) = true := by
  have h : check (two, [[0, 1, 2], [0, 1, 2]]) = true := by decide
  simpa only [possibleWinnerBordaDec, bitDecode_bitEncode, decide_eq_true_eq] using sound h

-- The ranking `[2, 0, 1]` gives `0` one point, for the alternative `1`.
example : ([0, 1, 2] : List ℕ).length - 1 - [2, 0, 1].idxOf 0 =
    {b ∈ [0, 1, 2].toFinset | [2, 0, 1].idxOf 0 < [2, 0, 1].idxOf b}.card :=
  points_eq_card (by decide) (by decide) (by decide)

-- The raw polynomial-time tests, on concrete maps.
example : PolyRaw fun p : ℕ × List ℕ => p.2.filter fun n => decide (n < p.1) :=
  polyFilter PolyRaw.snd (polyLt PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst))

example : PolyRaw fun p : ℕ × List ℕ => p.2.any fun n => decide (n = p.1) :=
  polyAny PolyRaw.snd (polyEq PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst))

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda
