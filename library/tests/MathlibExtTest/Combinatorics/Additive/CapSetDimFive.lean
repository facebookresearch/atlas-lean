/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Additive.CapSetDimFive

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted

-- The upper bound is attained by a cap of exactly 45 points.
example : ∃ s : Finset (Fin 5 → ZMod 3),
    s.card = 45 ∧ ThreeAPFree (s : Set (Fin 5 → ZMod 3)) := by
  obtain ⟨s, _, hcard, hs⟩ := addRothNumber_spec (Finset.univ : Finset (Fin 5 → ZMod 3))
  exact ⟨s, hcard.trans capSet_dim_five, hs⟩

-- Every 46-point set contains a progression with a distinct first and middle point.
example (s : Finset (Fin 5 → ZMod 3)) (hcard : s.card = 46) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a + c = b + b ∧ a ≠ b := by
  by_contra! h
  have hs : ThreeAPFree (s : Set (Fin 5 → ZMod 3)) := by
    intro a ha b hb c hc habc
    exact h a ha b hb c hc habc
  have hle := hs.le_addRothNumber (Finset.subset_univ s)
  rw [hcard, capSet_dim_five] at hle
  omega

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
