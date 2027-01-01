/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Lattices
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Tests for lattices in locally compact and Lie groups -/

open MeasureTheory WantedExt.Geometry.LatticesWanted

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G)

/-- A discrete group is a uniform lattice in itself: its quotient has one point. -/
example [DiscreteTopology G] : (lattices G μ).val.isUniform ⊤ := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  rw [(lattices G μ).property.2.1, (lattices G μ).property.1]
  refine ⟨⟨inferInstance, ?_⟩, inferInstance⟩
  let _ := borel (G ⧸ (⊤ : Subgroup G))
  have : BorelSpace (G ⧸ (⊤ : Subgroup G)) := ⟨rfl⟩
  refine ⟨Measure.dirac 1, by simp, inferInstance, inferInstance, ⟨?_⟩⟩
  intro g s _
  have h : (fun x : G ⧸ (⊤ : Subgroup G) => g • x) = id := funext fun _ => Subsingleton.elim _ _
  rw [h]
  rfl

/-- The uniform and nonuniform cases exhaust exactly the lattices. -/
example : (lattices G μ).val.isLattice Γ ↔
    (lattices G μ).val.isUniform Γ ∨ (lattices G μ).val.isNonuniform Γ := by
  rw [(lattices G μ).property.2.1, (lattices G μ).property.2.2.1, ← and_or_left]
  exact ⟨fun h => ⟨h, Classical.em _⟩, And.left⟩

/-- No lattice belongs to both cases. -/
example : ¬ ((lattices G μ).val.isUniform Γ ∧ (lattices G μ).val.isNonuniform Γ) := by
  rw [(lattices G μ).property.2.1, (lattices G μ).property.2.2.1]
  exact fun h => h.2.2 h.1.2

attribute [local instance] real_minSmoothness_three_leInfty

/-- Compact semisimple Lie groups are excluded even if the density condition is vacuous. -/
example (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞) G]
    [LieAlgebra.IsSemisimple ℝ
      (GroupLieAlgebra (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) G)]
    [h : CompactSpace G] : ¬ (lattices G μ).val.isIrreducible Γ := by
  rw [(lattices G μ).property.2.2.2 n]
  exact fun hΓ => hΓ.2.1 h
