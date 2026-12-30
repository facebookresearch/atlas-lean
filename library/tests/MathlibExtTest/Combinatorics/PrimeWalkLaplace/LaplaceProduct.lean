/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceProduct

/-!
# A first-order product rule
-/

open MathlibExt.Combinatorics.PrimeWalk
open scoped LSeries.notation

example {s h : ℝ} (hs : 0 < s) (hh : 0 ≤ h) {f g : ℕ → ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    moment (f ⍟ g) s h 1 = moment f s h 0 * moment g s h 1 +
      moment f s h 1 * moment g (s + h) h 0 := by
  simpa [Finset.sum_range_succ] using moment_convolution hs hh 1 hf hg
