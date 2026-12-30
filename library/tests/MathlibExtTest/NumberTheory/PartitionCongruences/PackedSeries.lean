/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PackedSeries

/-!
# Squaring an integral series prefix
-/

open MathlibExt.PartitionCongruences.Packed PowerSeries

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance levelBound : Fact (11 ≤ 11) := ⟨le_rfl⟩

example (a : ℂ⟦X⟧) (x : ℕ) (h : Jet 11 650 x a) :
    Jet 11 650 (times 11 650 x x) (a * a) := h.mul h (by decide)

example : digit (times 11 650 (pack (fun _ ↦ 120) 650) (pack (fun _ ↦ 120) 650)) 649 = 45 :=
  by decide +kernel
