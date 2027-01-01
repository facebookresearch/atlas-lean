/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Locally compact second countable Hausdorff spaces are Polish

A locally compact metric space is open in its completion, so it is completely metrizable
(`polishSpace_of_locallyCompact`).
-/

@[expose] public section

namespace MathlibExt.PolishOfLocallyCompact

open Set Filter Topology

/-- A locally compact, second countable, Hausdorff space is Polish. -/
theorem polishSpace_of_locallyCompact (Y : Type*) [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] : PolishSpace Y := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hemb : Topology.IsEmbedding ((↑) : Y → UniformSpace.Completion Y) :=
    UniformSpace.Completion.coe_isometry.isEmbedding
  have hopen : IsOpen (range ((↑) : Y → UniformSpace.Completion Y)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hCx
    refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hε) fun y hy ↦ ?_
    have hcl : IsClosed (((↑) : Y → UniformSpace.Completion Y) '' C) :=
      (hC.image hemb.continuous).isClosed
    have hy' : y ∈ closure (((↑) : Y → UniformSpace.Completion Y) '' C) := by
      rw [mem_closure_iff_nhds]
      intro t ht
      have h1 : t ∩ Metric.ball (x : UniformSpace.Completion Y) ε ∈ 𝓝 y :=
        inter_mem ht (Metric.isOpen_ball.mem_nhds hy)
      obtain ⟨_, ⟨ht', hb⟩, z, rfl⟩ :=
        mem_closure_iff_nhds.1 (UniformSpace.Completion.denseRange_coe y) _ h1
      refine ⟨z, ht', z, hball ?_, rfl⟩
      rw [Metric.mem_ball, UniformSpace.Completion.dist_eq] at hb
      exact hb
    rw [hcl.closure_eq] at hy'
    obtain ⟨z, -, rfl⟩ := hy'
    exact ⟨z, rfl⟩
  have h1 : PolishSpace (range ((↑) : Y → UniformSpace.Completion Y)) := hopen.polishSpace
  exact hemb.toHomeomorph.isClosedEmbedding.polishSpace

end MathlibExt.PolishOfLocallyCompact
