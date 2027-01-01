/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Partner

/-! # The total header reader and partner lookup on a framed column -/

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine

example : (parse [true, true]).count = 1 := by decide

example : (parse [true, false, true, false, true]).count = 3 := by decide

example : PolyCount fun w => (parse (afterFrame w)).mate (firstFrame w).length :=
  mateTime polyAfterFrame (.length polyFirstFrame)
