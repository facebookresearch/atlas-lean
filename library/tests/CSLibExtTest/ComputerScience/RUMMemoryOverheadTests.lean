/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.ComputerScience.RUMMemoryOverhead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the memory overhead of the RUM model -/

namespace Cslib.StorageEngines.RUM.MemoryOverheadTests

open Cslib.StorageEngines.RUM

/- Six units of total space over four units of base data give the overhead `3 / 2`. -/
example : memoryOverhead 4 6 = 3 / 2 := by
  norm_num [memoryOverhead]

/- Storage without auxiliary data has overhead `1`. -/
example (b : ℝ) (hb : 0 < b) : memoryOverhead b b = 1 := by
  simp [memoryOverhead, hb.ne']

/- Auxiliary data make the overhead at least `1`. -/
example (b s : ℝ) (hb : 0 < b) (hs : b ≤ s) : 1 ≤ memoryOverhead b s := by
  rw [memoryOverhead, le_div_iff₀ hb]
  linarith

/- Nonnegative amounts of space give a nonnegative overhead. -/
example (b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) : 0 ≤ memoryOverhead b s :=
  div_nonneg hs hb

/- With no base data the value is `0`, by the convention for division by zero. -/
example (s : ℝ) : memoryOverhead 0 s = 0 := by
  simp [memoryOverhead]

end Cslib.StorageEngines.RUM.MemoryOverheadTests
