/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceRainbowNumberPowDiffOfEven

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.RainbowPowerDifferenceRainbowNumberPowDiffOfEven

-- Here 17 - 1 = 16 = 2 ^ 4, so every prime factor of 17 - 1 divides 2.
example : sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod 17 → Fin r, Function.Surjective c →
    ∃ x y z : ZMod 17, x - y = z ^ 2 ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 3 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply (rainbowNumber_powDiff_of_even 17 2 ⟨1, rfl⟩).1
  intro q hq hdiv
  exact hq.dvd_of_dvd_pow (n := 4) hdiv

-- The factor 3 of 7 - 1 does not divide the exponent 2.
example : sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod 7 → Fin r, Function.Surjective c →
    ∃ x y z : ZMod 7, x - y = z ^ 2 ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply (rainbowNumber_powDiff_of_even 7 2 ⟨1, rfl⟩).2
  intro hcond
  exact (by decide : ¬ 3 ∣ 2) (hcond 3 (by decide) (by decide))

end MathlibExtTest.Combinatorics.Additive.RainbowPowerDifferenceRainbowNumberPowDiffOfEven
