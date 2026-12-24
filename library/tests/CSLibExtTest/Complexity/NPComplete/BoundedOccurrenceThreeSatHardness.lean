/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# The instance map and NP-hardness of 3-SAT WITH BOUNDED OCCURRENCES
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete BoundedOccurrenceThreeSat
open Cslib.Complexity

example : PolyManyOneRed Cslib.Complexity.Karp.sat3Dec boundedOccurrenceThreeSatDec :=
  sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat

example : NPHard boundedOccurrenceThreeSatDec :=
  NPHard.of_polyManyOneRed Karp.sat3Dec_npHard sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat

-- One clause `x₀ ∨ x₀ ∨ x₀`: its three occurrences on the variables `0`, `1`, `2`, and the
-- cycle `0 → 1 → 2 → 0`.
example : toInstance (1, [[(0, true), (0, true), (0, true)]]) =
    (3, [[(0, true), (1, true), (2, true)], [(0, false), (1, true), (1, true)],
      [(1, false), (2, true), (2, true)], [(2, false), (0, true), (0, true)]]) := by
  decide

-- One clause `¬x₀ ∨ ¬x₁ ∨ ¬x₁`: the single occurrence of `x₀` follows itself, and the two
-- occurrences of `x₁` follow each other.
example : toInstance (2, [[(0, false), (1, false), (1, false)]]) =
    (3, [[(0, false), (1, false), (2, false)], [(0, false), (0, true), (0, true)],
      [(1, false), (2, true), (2, true)], [(2, false), (1, true), (1, true)]]) := by
  decide

-- The empty formula gives the empty formula on no variables.
example : toInstance (5, []) = (0, []) := by decide

-- A clause with two literals, with literals of both signs, or with a variable out of range
-- gives the formula with an empty clause.
example : toInstance (1, [[(0, true), (0, true)]]) = (0, [[]]) := by decide
example : toInstance (1, [[(0, true), (0, false), (0, true)]]) = (0, [[]]) := by decide
example : toInstance (1, [[(1, true), (1, true), (1, true)]]) = (0, [[]]) := by decide

example : boundedOccurrenceThreeSatDec
    (bitEncode ((0, [[]]) : BoundedOccurrenceThreeSatInstance)) = false := by
  simp [boundedOccurrenceThreeSatDec, bitDecode_bitEncode, BoundedOccurrenceThreeSat.WellFormed]
