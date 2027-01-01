/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CoarserTopologiesCompleteCompactKourovka16Problem42
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Test the right uniformity and the topology order at the public interface. -/

open MathlibExt.Topology.CoarserTopologiesCompleteCompactKourovka16Problem42Wanted

example (G : Type) [CommGroup G] (τ : TopologicalSpace G) (hg : @IsTopologicalGroup G τ _)
    (ht : @T2Space G τ)
    (hc : ∀ (σ : TopologicalSpace G) (h : @IsTopologicalGroup G σ _), τ ≤ σ → @T2Space G σ →
      @CompleteSpace G (@IsTopologicalGroup.rightUniformSpace G _ σ h)) :
    @CompactSpace G τ := completeCoarserTopologiesImpliesCompact_holds G τ hg ht hc

example (G : Type) [CommGroup G] [Finite G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] : CompactSpace G := by
  apply completeCoarserTopologiesImpliesCompact_holds G _ inferInstance inferInstance
  intro σ h _ _
  let _ : UniformSpace G := @IsTopologicalGroup.rightUniformSpace G _ σ h
  infer_instance
