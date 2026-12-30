/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ClosedSubgroupSpaceNonDyadicKourovka9Problem49

/-! # Tests for the closed-subgroup space obstruction -/

open MathlibExt.Topology.ClosedSubgroupSpaceNonDyadicKourovka9Problem49Wanted
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
  (vietorisTopology)
open TopologicalSpace Cardinal

/-- In the totally disconnected case, dyadicity bounds the size of some basis. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (h : @IsDyadic _ (vietorisTopology G)) :
    ∃ B : Set (Set G), IsTopologicalBasis B ∧ #B ≤ aleph 2 := by
  by_contra! hw
  exact closedSubgroupSpaceNotDyadic_holds G (.inl inferInstance) hw h

/-- The abelian case excludes a given cube map without assuming total disconnectedness. -/
example {G κ : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hw : ∀ B : Set (Set G), IsTopologicalBasis B → aleph 2 < #B)
    (f : (κ → Bool) → {H : Subgroup G // IsClosed (H : Set G)})
    (hf : @Continuous _ _ _ (vietorisTopology G) f) : ¬ Function.Surjective f :=
  fun hs => closedSubgroupSpaceNotDyadic_holds G (.inr mul_comm) hw ⟨κ, f, hf, hs⟩

/-- The definition of dyadicity includes a singleton as the image of an empty product. -/
example : IsDyadic Unit :=
  ⟨Empty, fun _ => (), continuous_const, fun _ => ⟨fun _ => false, rfl⟩⟩
