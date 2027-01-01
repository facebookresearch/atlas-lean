/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Flags

/-! # Header scans and the two padded polarity flags -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

example : header false [true, true, false, true, false] = [true, false] := by decide

example : header true [false, true] = [] := by decide

example : lookup [true, false, false, true] 2 0 1 = some false := by decide +kernel

example : lookup [true, false, false, true] 2 0 0 = some true := by decide +kernel

example : lookup (paddedBits 2 [[some false], [some true]]) 2 1 1 = none := by
  rw [lookup_eq (by decide) (by decide) (by decide)]
  rfl
