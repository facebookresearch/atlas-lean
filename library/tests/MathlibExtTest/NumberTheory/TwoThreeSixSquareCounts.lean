/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoThreeSixSquareCounts

open MetaMathlibExt

example : let T (n : ℤ) : ℚ := (Nat.card {v : Fin 3 → ℤ // ∑ i, (v i)^2=n} : ℚ)/(2*(3:ℕ):ℚ)
    T 6 ≠ T 2 * T 3 := fun h ↦ (by decide : ¬(3=1 ∨ 3=2 ∨ 3=4 ∨ 3=8))
      ((normalized_square_counts_two_three_defect 3 (by decide)).2.mp h)
