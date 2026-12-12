/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BohrSet

/-!
# Tests for Bohr sets

With no frequencies the Bohr set is the whole group, and for a nonnegative radius it
contains `0`.
-/

open MathlibExt.Combinatorics.BohrSet

namespace MathlibExtTest.Combinatorics.Additive.BohrSet

example {G : Type*} [AddCommGroup G] (ρ : ℝ) : bohrSet (∅ : Finset (G →+ UnitAddCircle)) ρ =
    Set.univ := by
  ext x
  simp [bohrSet]

example {G : Type*} [AddCommGroup G] (Γ : Finset (G →+ UnitAddCircle)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : (0 : G) ∈ bohrSet Γ ρ := by
  intro γ _
  simpa using hρ

end MathlibExtTest.Combinatorics.Additive.BohrSet
