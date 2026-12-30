/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetBannerFreeHardness
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-! # The subdivision map on small graphs and malformed inputs -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete IndependentSetBannerFree
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

example : PolyManyOneRed indSetDec independentSetBannerFreeDec :=
  indSetDec_polyManyOneRed_independentSetBannerFree

example : NPHard independentSetBannerFreeDec :=
  NPHard.of_polyManyOneRed indSetDec_npHard indSetDec_polyManyOneRed_independentSetBannerFree

-- The edge `{0, 1}` becomes the path `0, 2, 3, 1`; vertex `4` is isolated, and the bound
-- `1` becomes `1 + 1 + 1`.
example : reduce (encodeKG 1 2 [true]) =
    bitEncode ((5, [(0, 2), (2, 3), (3, 1)], 3) : TriangleFreeIndependentSetInstance) := by
  decide

-- With no edges only the isolated vertex is added, so a zero bound stays positive.
example : reduce (encodeKG 0 2 [false]) =
    bitEncode ((3, [], 1) : TriangleFreeIndependentSetInstance) := by
  decide

-- A missing separator, truncated pair bits and excess pair bits give the fixed no-instance.
example : reduce [true, false, true] =
    bitEncode ((0, [], 1) : TriangleFreeIndependentSetInstance) := by
  decide

example : reduce (encodeKG 1 2 []) =
    bitEncode ((0, [], 1) : TriangleFreeIndependentSetInstance) := by
  decide

example : reduce (encodeKG 1 2 [true, true]) =
    bitEncode ((0, [], 1) : TriangleFreeIndependentSetInstance) := by
  decide
