/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveTelescopingFractions

example : Nonempty {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧
    ∑ j ∈ Finset.Ico p.1 p.2, (1 : ℚ)/((j : ℚ)*(j+1)) = 1/6} :=
  (Nat.card_consecutive_reciprocal_intervals (n := 6) (by decide)).1
