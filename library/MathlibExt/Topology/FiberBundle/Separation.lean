/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# Total spaces of fiber bundles are Hausdorff

The total space of a fiber bundle is Hausdorff when the base and the model fiber are
Hausdorff. Points in different fibers are separated through the continuous projection,
while points in the same fiber lie in the open source of one local trivialization.
-/

@[expose] public section

namespace FiberBundle

variable {B : Type*} {F : Type*} {E : B → Type*}
variable [TopologicalSpace B] [TopologicalSpace F]
variable [TopologicalSpace (Bundle.TotalSpace F E)]
variable [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
variable [T2Space B] [T2Space F]

/-- The total space of a fiber bundle over a Hausdorff base with Hausdorff fiber is Hausdorff. -/
instance t2Space_totalSpace : T2Space (Bundle.TotalSpace F E) := by
  rw [t2Space_iff]
  intro x y hxy
  by_cases hproj : x.proj = y.proj
  · let e := trivializationAt F E x.proj
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hy : y ∈ e.source := e.mem_source.mpr (hproj ▸ e.mem_source.mp hx)
    have : T2Space e.source :=
      .of_injective_continuous e.injOn.injective e.continuousOn.domRestrict
    exact separated_by_isOpenEmbedding (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      e.open_source.isOpenEmbedding_subtypeVal (Subtype.coe_ne_coe.mp hxy)
  · exact separated_by_continuous (FiberBundle.continuous_proj F E) hproj

end FiberBundle
