/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.IndependentSetK14FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The instance map and NP-hardness of INDEPENDENT SET on `K_1,4`-free graphs
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete IndependentSetK14Free
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec independentSetK14FreeDec :=
  satDec_polyManyOneRed_independentSetK14Free

example : NPHard independentSetK14FreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_independentSetK14Free

-- One clause `x₀ ∨ x₀ ∨ x₀`: three rows of one pair each, the triangle `6, 7, 8` of its
-- occurrences, all joined to the "false" vertex `1` of the row of the first occurrence, the
-- isolated vertex `9`, and the bound `5`.
example : toInstance (1, [[(0, true), (0, true), (0, true)]]) =
    (10, [(0, 1), (1, 6), (1, 7), (1, 8), (2, 3), (4, 5), (6, 7), (6, 8), (7, 8)], 5) := by
  decide

-- A negative clause joins its occurrences to the "true" vertex of that row instead.
example : (toInstance (1, [[(0, false), (0, false), (0, false)]])).2.1 =
    [(0, 1), (0, 6), (0, 7), (0, 8), (2, 3), (4, 5), (6, 7), (6, 8), (7, 8)] := by
  decide

-- The empty formula gives the single isolated vertex with the bound `1`.
example : toInstance (2, []) = (1, [], 1) := by decide

-- A clause with two literals, with literals of both signs, or with a variable out of range
-- gives the malformed instance.
example : toInstance (1, [[(0, true), (0, true)]]) = (0, [], 0) := by decide
example : toInstance (1, [[(0, true), (0, false), (0, true)]]) = (0, [], 0) := by decide
example : toInstance (1, [[(1, true), (1, true), (1, true)]]) = (0, [], 0) := by decide

example : independentSetK14FreeDec
    (bitEncode ((0, [], 0) : TriangleFreeIndependentSetInstance)) = false := by
  simp [independentSetK14FreeDec, bitDecode_bitEncode, IndependentSetK14Free.WellFormed]
