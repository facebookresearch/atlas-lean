/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneRelatorGroup

/-! # Tests for `MathlibExt.GroupTheory.OneRelatorGroup` -/

namespace MathlibExtTest.GroupTheory.OneRelatorGroup

open MathlibExt.GroupTheory.OnCoherenceOfOneRelatorGroupsWanted

/-- A one-relator group is a group presented with a single relation. -/
example (G : Type) [Group G] : Group.OneRelator G ↔
    ∃ n : ℕ, ∃ rel : FreeGroup (Fin n), Nonempty (PresentedGroup {rel} ≃* G) := Iff.rfl

end MathlibExtTest.GroupTheory.OneRelatorGroup
