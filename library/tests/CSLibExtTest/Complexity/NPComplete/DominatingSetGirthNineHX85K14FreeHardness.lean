/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The built graph and NP-hardness of DOMINATING SET on the class gc_529

The class is that of (C_4, …, C_8, H, X_85, triangle)-free ∩ K_1,4-free graphs.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete DominatingSetGirthNineHX85K14Free
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance)
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec dominatingSetGirthNineHX85K14FreeDec :=
  satDec_polyManyOneRed_dominatingSetGirthNineHX85K14Free

example : NPHard dominatingSetGirthNineHX85K14FreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_dominatingSetGirthNineHX85K14Free

-- One edge `(0, 1)`: the path `0, 2, 3, 4, 1` with the bound `1 + 0 + 1`.
example : build (2, [(0, 1)], 1) = (5, [(0, 2), (2, 3), (3, 4), (1, 4)], 2) := by decide

-- Two edges on three vertices: each vertex becomes a path on four positions with copies at `0`
-- and `3`, and the edge `j` becomes a path through `12 + 3 j`, `13 + 3 j` and `14 + 3 j`.
example : build (3, [(0, 1), (1, 2)], 1) =
    (18, [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (8, 9), (9, 10), (10, 11), (0, 12),
      (12, 13), (13, 14), (4, 14), (7, 15), (15, 16), (16, 17), (11, 17)], 6) := by
  decide

-- The number of vertices is capped by the length of the input string.
example : cap ((5, [], 0, 0), [true, false]) = 2 := by decide

-- A bound above the number of vertices gives the malformed instance, which is rejected.
example : transform ((1, [], 2, 1), [true, true, true]) = (0, [], 0) := by decide

example : dominatingSetGirthNineHX85K14FreeDec
    (bitEncode ((0, [], 0) : DominatingSetInstance)) = false := by
  simp [dominatingSetGirthNineHX85K14FreeDec, bitDecode_bitEncode, WellFormed]
