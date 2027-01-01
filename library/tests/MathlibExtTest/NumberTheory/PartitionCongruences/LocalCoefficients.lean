/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.LocalCoefficients

/-!
# Denominators at eleven
-/

open MathlibExt.PartitionCongruences

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

example : (3000 : ℂ)⁻¹ ∈ integral 11 := by
  exact_mod_cast inverse_mem (p := 11) (n := 3000) (by decide) (by decide)

example : ¬Multiple 11 2 22 := by
  intro h
  have hd : 11 ^ 2 ∣ (22 : ℕ) := Multiple.nat_dvd (by simpa using h)
  exact (by decide : ¬11 ^ 2 ∣ (22 : ℕ)) hd
