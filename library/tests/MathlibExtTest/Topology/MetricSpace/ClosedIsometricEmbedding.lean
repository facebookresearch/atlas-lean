/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.ClosedIsometricEmbedding
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

/-! # Tests for closed isometric embeddings -/

-- The usual rational metric is incomplete, so its closed image cannot lie in a complete target.
example :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (f : ℚ → V),
      Isometry f ∧ IsClosed (Set.range f) ∧ ¬ CompleteSpace V := by
  have hQ : ¬ CompleteSpace ℚ := by
    intro h
    have hclosed : IsClosed (Set.range ((↑) : ℚ → ℝ)) :=
      Rat.isUniformEmbedding_coe_real.isUniformInducing.isComplete_range.isClosed
    exact irrational_sqrt_two (hclosed.closure_subset (Rat.denseRange_cast _))
  obtain ⟨V, _, _, f, hf, hc⟩ := Metric.exists_closed_isometric_embedding ℚ
  exact ⟨V, ‹_›, ‹_›, f, hf, hc, fun h ↦ hQ (hf.isUniformInducing.completeSpace hc.isComplete)⟩

example :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (f : Empty → V),
      Isometry f ∧ IsClosed (Set.range f) ∧ Set.range f = ∅ := by
  obtain ⟨V, _, _, f, hf, hc⟩ := Metric.exists_closed_isometric_embedding Empty
  exact ⟨V, ‹_›, ‹_›, f, hf, hc, Set.range_eq_empty f⟩

example :
    ∃ (V : Type 1) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (f : PUnit.{2} → V),
      Isometry f ∧ IsClosed (Set.range f) ∧ Set.range f = {f PUnit.unit} := by
  obtain ⟨V, _, _, f, hf, hc⟩ := Metric.exists_closed_isometric_embedding PUnit.{2}
  refine ⟨V, ‹_›, ‹_›, f, hf, hc, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨⟩, rfl⟩
    exact Set.mem_singleton _
  · intro hy
    obtain rfl := Set.mem_singleton_iff.1 hy
    exact Set.mem_range_self _
