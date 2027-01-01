/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.VietorisCountableNoncompact.CompactGroup
import Mathlib.Topology.AlexandrovDiscrete

/-!
# Discrete groups and σ-compactness of the Vietoris space
-/

open VietorisSubgroups Set
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

attribute [local instance] vietorisTopology

/-- For a discrete group even the underlying set has to be countable. -/
example (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [SigmaCompactSpace (Space G)] : Countable G := by
  have := VietorisSubgroups.sigmaCompactSpace G
  rw [← countable_univ_iff, ← iUnion_compactCovering G]
  exact countable_iUnion fun n ↦ (isCompact_compactCovering G n).finite_of_discrete.countable
