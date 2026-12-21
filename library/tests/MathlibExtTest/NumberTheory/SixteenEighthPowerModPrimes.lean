/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SixteenEighthPowerModPrimes

-- A prime of residue class five and the obstruction at the power of two.
example : ∃ x : ZMod 13, x ^ 8 = 16 :=
  ZMod.sixteen_eighth_power_prime_not_mod_thirtytwo.1 13 (by decide)

example (x : ZMod 32) : x ^ 8 ≠ 16 := fun h ↦
  ZMod.sixteen_eighth_power_prime_not_mod_thirtytwo.2 ⟨x, h⟩
