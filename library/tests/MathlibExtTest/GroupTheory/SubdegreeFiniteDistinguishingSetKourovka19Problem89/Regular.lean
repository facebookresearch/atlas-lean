/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Regular

/-!
# A single regular subset from the primitive group estimate
-/

open DistinguishingSet MulAction Equiv

example : ∃ K : ℕ, ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (P : Subgroup (Perm Y)),
    IsPreprimitive P Y → K < Nat.card Y → ¬alternatingGroup Y ≤ P →
      ∃ B : Set Y, ∀ g : P, g.val '' B = B → g = 1 := by
  obtain ⟨K, _, h⟩ := primitive_bound
  refine ⟨K, fun Y _ _ P hp hn ha => ?_⟩
  obtain ⟨B, hb⟩ := (h Y P hp hn).resolve_left ha
  exact ⟨B 0, fun g he => (hb 0 0 g he).2⟩
