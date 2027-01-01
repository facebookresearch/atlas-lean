/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Packing

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : (∑ j, size 0 ([0, 2, 0, 1].get j)) = target 0 3 := by
  simpa using total_size (as := [0, 2, 0, 1]) (P := 0) (b := 3) rfl (by decide)

example : size 1 3 ≠ target 1 3 := by decide
