/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Repairs

/-!
# Tests for repairs under primary keys

With facts `(key, value)` keyed by their first component, the instance `{(0, 0), (0, 1)}` has the
repair `{(0, 0)}`, and the property "value is zero" does not hold in every repair, since the block
of key `0` contains `(0, 1)`.
-/

open Cslib.Databases.Repairs

namespace CSLibExtTest.Databases.RepairsTests

example : IsRepair Prod.fst ({(0, 0), (0, 1)} : Set (ℕ × ℕ)) {(0, 0)} := by
  refine (isRepair_iff Prod.fst _ _).2 ⟨by simp, fun f hf => ⟨(0, 0), ⟨rfl, by simp, ?_⟩, ?_⟩⟩
  · rcases hf with rfl | rfl <;> rfl
  · rintro g ⟨hg, -⟩
    exact hg

example : ¬ ∀ r, IsRepair Prod.fst ({(0, 0), (0, 1)} : Set (ℕ × ℕ)) r →
    ∃ g ∈ r, g.2 = 0 := by
  rw [forall_isRepair_exists_iff]
  rintro ⟨f, hf, hall⟩
  have h01 : ((0 : ℕ), (1 : ℕ)) ∈ block Prod.fst ({(0, 0), (0, 1)} : Set (ℕ × ℕ)) f := by
    refine ⟨by simp, ?_⟩
    rcases hf with rfl | rfl <;> rfl
  exact absurd (hall _ h01) (by decide)

end CSLibExtTest.Databases.RepairsTests
