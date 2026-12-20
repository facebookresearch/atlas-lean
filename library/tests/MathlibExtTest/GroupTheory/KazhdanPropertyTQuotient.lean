/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KazhdanPropertyTQuotient

/-! Tests for `hasPropertyT_quotient`: the quotients of a locally compact Hausdorff group with
property (T) by the whole group and by the trivial subgroup have property (T), and so do quotients
of quotients. -/

namespace MathlibExtTest.GroupTheory.KazhdanPropertyTQuotient

open MathlibExt.GroupTheory.KazhdanPropertyTWanted

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

-- The whole group is closed.
instance instIsClosedTopSubgroup : IsClosed ((⊤ : Subgroup G) : Set G) := by
  rw [Subgroup.coe_top]
  exact isClosed_univ

-- The quotient by the whole group, a trivial group.
example (hG : HasPropertyT G) : HasPropertyT (G ⧸ (⊤ : Subgroup G)) :=
  hasPropertyT_quotient hG ⊤

-- The quotient by the trivial subgroup.
example (hG : HasPropertyT G) : HasPropertyT (G ⧸ (⊥ : Subgroup G)) :=
  hasPropertyT_quotient hG ⊥

-- A quotient of a quotient: the instances on `G ⧸ N` let the theorem apply again.
example (hG : HasPropertyT G) (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)]
    (M : Subgroup (G ⧸ N)) [M.Normal] [IsClosed (M : Set (G ⧸ N))] :
    HasPropertyT ((G ⧸ N) ⧸ M) :=
  hasPropertyT_quotient (hasPropertyT_quotient hG N) M

end MathlibExtTest.GroupTheory.KazhdanPropertyTQuotient
