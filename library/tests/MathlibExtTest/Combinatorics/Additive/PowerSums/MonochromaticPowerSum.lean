/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PowerSums.MonochromaticPowerSum

open MathlibExt.Combinatorics.MonochromaticSquareSumErdosProblem439Wanted

-- Both witnesses must be positive and distinct, even when the exponent is odd.
example {r : ℕ} (c : ℕ → Fin r) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ ∃ z : ℕ, x + y = z ^ 3 :=
  monochromaticPowerSum_holds 3 (by decide) r c

-- At the lower endpoint, use the parity coloring and write the square as a product.
example : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ x % 2 = y % 2 ∧ ∃ z : ℕ, x + y = z * z := by
  obtain ⟨x, y, hx, hy, hne, hc, z, hz⟩ := monochromaticPowerSum_holds 2 (by decide) 2
    (fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩)
  exact ⟨x, y, hx, hy, hne, congrArg Fin.val hc, z, hz.trans (pow_two z)⟩
