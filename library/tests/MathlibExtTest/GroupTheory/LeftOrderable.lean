/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LeftOrderable

namespace LeftOrderableTest

open MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted

/-- Left-orderability is the existence of a linear order invariant under left multiplication. -/
example (G : Type*) [Group G] :
    IsLeftOrderable G ↔ ∃ r : LinearOrder G, letI := r; ∀ a b c : G, a ≤ b → c * a ≤ c * b :=
  Iff.rfl

/-- A left-invariant linear order witnesses left-orderability. -/
example (G : Type*) [Group G] (r : LinearOrder G)
    (h : letI := r; ∀ a b c : G, a ≤ b → c * a ≤ c * b) : IsLeftOrderable G :=
  ⟨r, h⟩

end LeftOrderableTest
