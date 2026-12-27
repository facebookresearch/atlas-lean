/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckNIZCountSmallValues

open MetaMathlibExt

example : ∃ D : ℤ, ∀ d ≤ D,
    {p : ℕ × ℕ | p.2 < Nat.fib (p.1 + 2) ∧ zeckAdicOfNat p.2 ∈ zeckNIZ 4 p.1 ∧
      zeckAdicVariation 4 (zeckAdicOfNat p.2) = d}.encard = 8 := by
  obtain ⟨D, hD⟩ := zeckNIZ_count_small_values (r := 4) (by decide)
  refine ⟨D, fun d hd => ?_⟩
  rw [hD d hd]
  norm_num
