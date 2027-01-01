/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.VietorisCountableNoncompact.Escape

/-!
# Tests of upper tests on compact families
-/

open VietorisSubgroups
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

attribute [local instance] vietorisTopology

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- On a singleton family a compact separator detects a failure of containment. -/
example (H K : Space G) (hn : ¬ IsCompact (K.1 : Set G)) (hle : ¬ K.1 ≤ H.1) :
    ∃ C : Set G, IsCompact C ∧ (H.1 : Set G) ⊆ Cᶜ ∧ ((K.1 : Set G) ∩ C).Nonempty := by
  obtain ⟨C, hc, hH, hK⟩ := exists_compact_separator
    (isCompact_singleton (x := K)) (by simpa) H
  refine ⟨C, hc, hH, ?_⟩
  by_contra h
  exact hle (hK K rfl fun x hx hxC ↦ h ⟨x, hx, hxC⟩)
