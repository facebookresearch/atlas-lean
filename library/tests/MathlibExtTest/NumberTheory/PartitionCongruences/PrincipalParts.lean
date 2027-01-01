/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PrincipalParts

/-!
# Descent across the pole-order gap at eleven
-/

open MathlibExt.PartitionCongruences UpperHalfPlane Filter
open scoped Topology

example (S : Subring ℂ) (F : ℕ → ℍ → ℂ) (A : ℕ → PowerSeries ℂ) (h : Family S 11 F A)
    (f : ℍ → ℂ) (hl : Level 11 f) (hi : Tendsto f atImInfty (𝓝 0))
    (hb : Principal S 11 3 1 f) : f = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨_, hc, _⟩ := h.descend hl hi hb
  simpa [start] using hc

example : degree 11 10 = 10 ∧ degree 11 11 = 9 ∧ cost 11 11 = 12 := by decide
