/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Operations

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example : ((splitFirst 0).extendLanes 3 5).Computes 4 5 (dupAt 3) :=
  dup_computes 3 0 (by decide)

example : ((mergeFirst 1).extendLanes 2 5).Computes 5 4 (nandAt 2) :=
  nand_computes 2 1 (by decide)

example (a b c d : Bool) : nandAt 1 (dupAt 1 [a, b, c, d]) = [a, !b, c, d] := by
  cases b <;> rfl

example : (bundle [true, false, true, false, true]).length = 128 := by
  have h := idle_computes (n := 5) (by decide)
  exact (h.drive.lengths (a := [true, false, true, false, true]) rfl).1.trans h.width
