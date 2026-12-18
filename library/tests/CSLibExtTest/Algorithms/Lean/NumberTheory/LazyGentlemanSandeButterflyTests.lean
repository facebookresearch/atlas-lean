/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.LazyGentlemanSandeButterfly

/-! Concrete word traces for Harvey's modified Shoup butterfly. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LazyGentlemanSandeButterfly

-- At the correction threshold the sum reduces to zero. Low words 0 and 27 wrap to 5.
example : butterfly 32 7 6 27 8 6 = ⟨16, 13, 0, 5⟩ := by decide

-- The largest difference word produces a lazy residue 8, not the canonical residue 1.
example : butterfly 32 7 6 27 13 0 = ⟨27, 22, 13, 8⟩ := by decide

-- Negative X - Y gives the smallest positive difference word rather than truncating at zero.
example : butterfly 32 7 6 27 0 13 = ⟨1, 0, 13, 6⟩ := by decide

-- At the largest unadjusted sum the result still fits after one subtraction of 2p.
example : butterfly 32 7 6 27 13 13 = ⟨14, 11, 12, 7⟩ := by decide

example : Int.ModEq 7 ((butterfly 32 7 6 27 0 13).twiddled : ℤ) (6 * (0 - 13)) := by
  obtain ⟨_, _, _, _, _, h⟩ := butterfly_correct (β := 32) (p := 7) (W := 6) (W' := 27)
    (X := 0) (Y := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h

end Cslib.Algorithms.Lean.LazyGentlemanSandeButterfly
