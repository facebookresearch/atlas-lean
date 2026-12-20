/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Peel

/-! Deleting an item from a singleton can eliminate an unnecessary occupied bin. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsPeel

example : rank (fun _ : ℕ => 2) 4 (put (fun _ => 2) 4 0 [[1]]) <
    rank (fun _ : ℕ => 2) 4 [[0],[1]] := by decide

end Cslib.Algorithms.Lean.OfflinePacking.TestsPeel
