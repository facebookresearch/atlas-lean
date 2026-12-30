/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceScales

/-!
# Two successive scales
-/

open MathlibExt.Combinatorics.PrimeWalk Filter

example : ∀ᶠ t : ℝ in atTop, ∀ z : ℂ, ¬Minor t z →
    ¬Minor (t ^ 32) z → Major t z := by
  simpa [scale] using major_of_two (show 0 < 1 by decide)
