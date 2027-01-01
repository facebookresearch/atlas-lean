/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IteratedShuffleMembershipHardness
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # Tests of the reduction to iterated shuffle membership -/

open MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp

-- The empty graph has an empty clique. In contrast, the sentinel for undecodable SAT
-- inputs asks for a vertex, producing a nonempty output with an empty repeated word.
example : graphInstance 0 0 [] = ([], []) := rfl

example (x : List Bool) (h : Cslib.CookLevin.decodeCNF x = none) :
    convertClique (reduceClique x) = bitEncode (([2, 0, 0, 1] : List ℕ), ([] : List ℕ)) := by
  rw [reduceClique, h]
  rfl

-- Reusing a vertex fails its diagonal column. Choosing two distinct vertices fails
-- their increasing column precisely when the edge is missing.
example : total (entry 2 [true]) [0, 0] (some (0, 0)) = 2 ∧
    total (entry 2 [false]) [0, 1] (some (0, 1)) = 2 ∧
    total (entry 2 [true]) [0, 1] (some (0, 1)) = 1 := by decide

-- A slack row fills a missing unit; its dummy leaves the total unchanged.
example : total (entry 2 [false]) [slack 2 0 1] (some (0, 1)) = 1 ∧
    total (entry 2 [false]) [1, slack 2 0 1 + 4] (some (0, 1)) = 1 := by decide
