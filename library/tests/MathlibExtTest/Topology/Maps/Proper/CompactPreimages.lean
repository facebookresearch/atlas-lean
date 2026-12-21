/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.Proper.CompactPreimages
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Tests for properness by compact inverse images -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Neither the definition nor the identity example requires separation.
example : IsProperMapByCompactPreimages (id : X → X) :=
  ⟨continuous_id, fun _ hK ↦ hK⟩

-- Continuity alone does not suffice: a point can have noncompact preimage.
example (hX : ¬ IsCompact (Set.univ : Set X)) (y : Y) :
    ¬ IsProperMapByCompactPreimages (fun _ : X ↦ y) := by
  intro h
  apply hX
  simpa using h.2 (isCompact_singleton (x := y))

-- In the setting of Mathlib's characterization the two predicates agree.
example [T2Space Y] [CompactlyCoherentSpace Y] (f : X → Y) :
    IsProperMap f ↔ IsProperMapByCompactPreimages f :=
  isProperMap_iff_isCompact_preimage
