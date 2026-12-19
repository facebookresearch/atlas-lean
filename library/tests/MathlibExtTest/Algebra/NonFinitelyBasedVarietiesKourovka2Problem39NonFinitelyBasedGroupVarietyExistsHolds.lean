/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39NonFinitelyBasedGroupVarietyExistsHolds

/-!
# Tests for a group variety without a finite basis
-/

namespace MathlibExtTest.Algebra

open MathlibExt.Algebra.VarietyIdentitiesShared
open MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39Wanted

example : ∃ (G : Type) (_ : Group G),
    ∀ B : Finset (FreeGroup ℕ), (∀ w ∈ B, IsGroupLaw G w) →
      ∃ (H : Type) (_ : Group H), (∀ w ∈ B, IsGroupLaw H w) ∧
        ∃ w, IsGroupLaw G w ∧ ¬ IsGroupLaw H w := by
  classical
  obtain ⟨G, instG, hG⟩ := nonFinitelyBasedGroupVarietyExists_holds
  refine ⟨G, instG, fun B hB => ?_⟩
  by_contra h
  apply hG
  refine ⟨B, hB, fun H instH hH w hw => ?_⟩
  by_contra hw'
  exact h ⟨H, instH, hH, w, hw, hw'⟩

-- The empty candidate basis gives two groups with different theories of identities.
example : ∃ (G H : Type) (_ : Group G) (_ : Group H) (w : FreeGroup ℕ),
    IsGroupLaw G w ∧ ¬ IsGroupLaw H w := by
  classical
  obtain ⟨G, instG, hG⟩ := nonFinitelyBasedGroupVarietyExists_holds
  refine ⟨G, ?_⟩
  by_contra h
  apply hG
  refine ⟨∅, by simp, fun H instH _ w hw => ?_⟩
  by_contra hw'
  exact h ⟨H, instG, instH, w, hw, hw'⟩

end MathlibExtTest.Algebra
