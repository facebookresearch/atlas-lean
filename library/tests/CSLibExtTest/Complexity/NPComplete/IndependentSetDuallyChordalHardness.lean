/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetDuallyChordalHardness
import CSLibExt.Complexity.NPComplete.IndependentSetDuallyChordalMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for INDEPENDENT SET on dually chordal graphs -/

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

example : PolyManyOneRed Cslib.CookLevin.satDec independentSetDuallyChordalDec :=
  satDec_polyManyOneRed_independentSetDuallyChordal

example : NPComplete independentSetDuallyChordalDec :=
  NPComplete.mk independentSetDuallyChordal_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_independentSetDuallyChordal)

-- Neither a missing header nor a missing pair bit may count as the empty graph.
example : convert [] = [] := rfl
example : convert (encodeKG 0 2 []) = [] := rfl

-- The new vertex must not turn the empty graph into a yes-instance for target one.
example : convert (encodeKG 1 0 []) = [] := rfl
example : convert (encodeKG 0 0 []) = bitEncode ((1, [], 1) : TriangleFreeIndependentSetInstance) :=
  rfl
example : convert (encodeKG 1 1 []) = bitEncode (2, [(0, 1)], 1) := rfl

-- With target two, the old pair bit distinguishes a path from a triangle.
example : convert (encodeKG 2 2 [false]) = bitEncode (3, [(0, 2), (1, 2)], 2) := rfl
example : convert (encodeKG 2 2 [true]) = bitEncode (3, [(0, 2), (1, 2), (0, 1)], 2) := rfl
