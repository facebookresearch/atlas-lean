/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Compactness.CompactIntersections

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]

-- A family with no indices is allowed: its intersection is the whole ambient space.
example (K : Empty → Set X) : ∃ F : Finset Empty, (⋂ i ∈ F, K i) ⊆ univ :=
  isOpen_univ.exists_finset_biInter_subset_of_isCompact (fun i ↦ nomatch i) (subset_univ _)

-- The first term can be a singleton, even in a noncompact ambient space.
example (x : X) : IsConnected (⋂ _n : ℕ, ({x} : Set X)) :=
  isConnected_iInter_of_antitone_isCompact (K := fun _ ↦ {x}) antitone_const
    (fun _ ↦ isCompact_singleton) (fun _ ↦ isConnected_singleton)
