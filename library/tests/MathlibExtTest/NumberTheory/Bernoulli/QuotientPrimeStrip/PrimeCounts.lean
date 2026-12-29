/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PrimeCounts

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset Real Filter

example : ∀ᶠ X : ℝ in atTop, |(Nat.primeCounting ⌊X⌋₊ : ℝ) * log X - ⌊X⌋₊| ≤
    (1 / 2) * ⌊X⌋₊ := by
  filter_upwards [uniform_prime_count (by norm_num : (0 : ℝ) < 1 / 2), eventually_scale]
    with X h a
  exact h _ (mem_Icc.mpr ⟨le_rfl, a.floor_lt.le⟩)

example : ∀ᶠ X : ℝ in atTop, ∀ k ∈ Icc ⌊X⌋₊ ⌊X * (log X ^ 2) ^ 2⌋₊,
    (k.primeCounting : ℝ) * log X ≤ 2 * k := by
  filter_upwards [uniform_prime_count zero_lt_one] with X h k hk
  linarith [(abs_le.mp (h k hk)).2]
