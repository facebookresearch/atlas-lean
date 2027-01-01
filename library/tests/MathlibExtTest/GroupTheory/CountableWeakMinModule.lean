/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Artinian.Defs
import MathlibExt.GroupTheory.CountableWeakMinModule

/-- An Artinian module over a countable commutative ring satisfies the criterion:
a minimal term of any descending sequence has index one over its successor. -/
example (R M : Type*) [CommRing R] [Countable R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] : Countable M := by
  apply Submodule.countable_of_weakMin (R := R)
  intro U hU
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range U) (Set.range_nonempty _)
  have heq := (hU n).eq_of_not_lt (hmin (U (n + 1)) (Set.mem_range_self _))
  exact ⟨n, by rw [heq, AddSubgroup.relIndex_self]; exact one_ne_zero⟩
