/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Countable

/-!
# The countability statement for the Vietoris topology
-/

open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

/-- The hypothesis uses the two original families of open sets, with no countability
assumption on the group. -/
example (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (h : @SigmaCompactSpace {H : Subgroup G // IsClosed (H : Set G)}
      (TopologicalSpace.generateFrom
        ({S | ∃ U : Set G, IsOpen U ∧ S = {H | (H.1 : Set G) ⊆ U}} ∪
          {S | ∃ U : Set G, IsOpen U ∧ S = {H | ((H.1 : Set G) ∩ U).Nonempty}}))) :
    {H : {H : Subgroup G // IsClosed (H : Set G)} | ¬ IsCompact (H.1 : Set G)}.Countable :=
  sigmaCompactSubgroupSpaceCountableNoncompact_holds G h
