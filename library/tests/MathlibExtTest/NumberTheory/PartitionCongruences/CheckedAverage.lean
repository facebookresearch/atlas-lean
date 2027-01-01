/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.CheckedAverage

/-!
# Using a checked row for the first twist at five
-/

open MathlibExt.PartitionCongruences MathlibExt.PartitionCongruences.Packed
  UpperHalfPlane PowerSeries

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

example {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧} {B : ℕ → ℕ} {x : ℕ}
    (t : Twist 5) (h : Family (integral 5) 5 F A)
    (hb : ∀ j, start 5 ≤ j → Jet 5 7 (B j) (A j))
    (hx : Jet 5 7 x (transform 5 1 (A 0))) (ht : check 5 1 0 B 6 1 x = true) :
    Good 5 F 1 0 :=
  checked_average (Or.inl rfl) t h le_rfl (Or.inl ⟨rfl, rfl⟩) (by decide) hb hx ht
