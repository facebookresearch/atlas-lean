/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KomlosSublogUpperBound

open MatrixDiscrepancy KomlosDiscrepancyWanted

namespace MathlibExtTest.KomlosSublogUpperBound

example : banaszczykSublogUpperBound := banaszczykSublogUpperBound_holds

example : beckSpencerGluskinLogUpperBound := beckSpencerGluskinLogUpperBound_holds

-- With `ε = 1`, the Komlós constant is eventually at most the natural logarithm.
example : ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (Real.log n) := by
  simpa only [one_mul] using banaszczykSublogUpperBound_holds 1 one_pos

-- The bound is eventual: it cannot hold from dimension one, where the logarithm vanishes.
example : ¬ dimensionConstant 1 ≤ ENNReal.ofReal (1 * Real.log (1 : ℕ)) := by
  simp [dimensionConstant_one]

end MathlibExtTest.KomlosSublogUpperBound
