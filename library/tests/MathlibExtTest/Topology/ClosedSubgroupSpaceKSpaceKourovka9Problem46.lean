/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Topology.ClosedSubgroupSpaceKSpaceKourovka9Problem46

/-!
# Tests for the Vietoris space of closed subgroups
-/

open MathlibExt.Topology.ClosedSubgroupSpaceKSpaceKourovka9Problem46Wanted
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
  (vietorisTopology)

attribute [local instance] vietorisTopology

/-- A noncompact, nondiscrete ambient group. -/
example : @CompactlyGeneratedSpace _ (vietorisTopology (Multiplicative ℝ)) :=
  closedSubgroupSpaceIsKSpace_holds (Multiplicative ℝ)

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]

local notation "ClosedSubs" => {H : Subgroup G // IsClosed (H : Set G)}

/-- When `G` is compact, the compact-set argument covers the whole space. -/
example [CompactSpace G] : IsSeqCompact (Set.univ : Set ClosedSubs) := by
  simpa using ClosedSubgroupSpace.isSeqCompact_subgroups_subset (isCompact_univ (X := G))

/-- Openness can be tested by continuous maps from compact Hausdorff spaces. -/
example [LocallyCompactSpace G] (A : Set ClosedSubs)
    (h : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      ∀ f : X → ClosedSubs, Continuous f → IsOpen (f ⁻¹' A)) : IsOpen A := by
  have := closedSubgroupSpaceIsKSpace_holds G
  exact CompactlyGeneratedSpace.isOpen' h
