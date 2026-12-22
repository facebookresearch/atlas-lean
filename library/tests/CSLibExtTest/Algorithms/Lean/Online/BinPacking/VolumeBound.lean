/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.BinPacking.VolumeBound

/-!
# Tests for packings and the volume bound

At capacity 10, the items `[6, 5, 4]` need at least two bins by the volume bound, and two
bins holding `6` and `5` are jointly overfull.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.BinPacking.VolumeBound

open Cslib.Algorithms.Lean.Online.BinPacking

example (bins : List (List ℕ)) (h : IsPacking [6, 5, 4] 10 bins) : 2 ≤ bins.length := by
  have := ((packings_volume_bound ([6, 5, 4], 10, 0) (by decide)).2.2.1 bins h).2
    (by norm_num)
  have h : (3 / 2 : ℝ) ≤ bins.length := by norm_num at this; exact this
  have h1 : (1 : ℝ) < bins.length := by linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast h1)

example : JointlyOverfull 10 [6] [5] :=
  ((packings_volume_bound ([6, 5, 4], 10, 0) (by decide)).2.2.2 [6] [5]).2 (by decide)

end CSLibExtTest.Algorithms.Lean.Online.BinPacking.VolumeBound
