/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KazhdanPropertyTCompactlyGenerated

/-! Tests for `hasPropertyT_compactly_generated`: a locally compact Hausdorff group with property
(T) has a compact generating set, a discrete one is finitely generated, and a discrete group that
is not finitely generated does not have property (T). -/

namespace MathlibExtTest.GroupTheory.KazhdanPropertyTCompactlyGenerated

open MathlibExt.GroupTheory.KazhdanPropertyTWanted

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

-- A compact generating set.
example (hG : HasPropertyT G) : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤ :=
  (hasPropertyT_compactly_generated hG).1

-- The discrete case.
example [DiscreteTopology G] (hG : HasPropertyT G) : Group.FG G :=
  (hasPropertyT_compactly_generated hG).2 inferInstance

-- The contrapositive: a discrete group that is not finitely generated lacks property (T).
example [DiscreteTopology G] (h : ¬ Group.FG G) : ¬ HasPropertyT G :=
  fun hG => h ((hasPropertyT_compactly_generated hG).2 inferInstance)

end MathlibExtTest.GroupTheory.KazhdanPropertyTCompactlyGenerated
