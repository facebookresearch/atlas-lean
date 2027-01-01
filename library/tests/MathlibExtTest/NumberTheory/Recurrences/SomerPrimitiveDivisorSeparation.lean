/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorSeparation

open MetaMathlibExt.Somer Filter Real

-- The bound also holds along every cofinal subsequence.
example {z : ℂ} (hz : ‖z‖ = 1) (ho : ∀ k : ℕ, 0 < k → z ^ k ≠ 1)
    {B : ℤ} (hb : B ≠ 0) (ht : ∀ r, ∃ c : ℤ, (B : ℂ) ^ r * powerTrace z r = c)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∀ᶠ m in atTop, exp (-√(u m : ℝ)) < ‖z ^ u m - 1‖ :=
  hu.eventually (eventually_pow_sub_one_lower hz ho hb ht)
