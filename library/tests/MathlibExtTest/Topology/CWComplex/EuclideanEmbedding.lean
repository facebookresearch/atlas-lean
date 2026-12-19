/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.EuclideanEmbedding
import Mathlib.Topology.Metrizable.Basic

/-! # Tests for Euclidean embeddings of finite CW pairs -/

open Set Topology Metric Function ContinuousMap
open Topology.CWComplex.EuclideanEmbedding

namespace MathlibExtTest.FiniteCWEmbedding
noncomputable section

-- Use Mathlib's discrete CW structure, without supplying compactness or an ambient embedding.
private theorem finiteVertices (X : Type) [TopologicalSpace X] [DiscreteTopology X] [Finite X] :
    RelCWComplex.Finite (univ : Set X) where
  eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    cases n with
    | zero => omega
    | succ n => exact inferInstanceAs (IsEmpty PEmpty)⟩
  finite_cell n := by
    cases n with
    | zero => exact inferInstanceAs (Finite (univ : Set X))
    | succ n => exact inferInstanceAs (Finite PEmpty)

private abbrev V := Fin 3
private abbrev S : Set V := {0, 2}
private def ends : RelCWComplex.Subcomplex (univ : Set V) where
  carrier := S
  I n := {j | RelCWComplex.openCell (C := (univ : Set V)) n j ⊆ S}
  closed' := isClosed_discrete _
  union' := by
    rw [empty_union]; apply subset_antisymm
    · exact iUnion₂_subset fun n j ↦ j.property
    · intro x hx
      let j : RelCWComplex.cell (univ : Set V) 0 := (⟨x, trivial⟩ : (univ : Set V))
      have eq : RelCWComplex.openCell (C := (univ : Set V)) 0 j = {x} :=
        RelCWComplex.openCell_zero_eq_singleton (j := j)
      have sub : RelCWComplex.openCell 0 j ⊆ S := eq.symm ▸ singleton_subset_iff.mpr hx
      exact mem_iUnion₂.mpr ⟨0, ⟨j, sub⟩, (show x ∈ RelCWComplex.openCell 0 j from eq.symm ▸ rfl)⟩

-- Two specified vertices must retain -1 and 3 in the old coordinate and acquire no new
-- coordinates. The middle vertex must leave that coordinate plane, not merely avoid the
-- two prescribed points in it.
example : ∃ n : ℕ, ∃ F : C(V, (Fin 1 → ℝ) × (Fin n → ℝ)), IsClosedEmbedding F ∧
    F 0 = (fun _ ↦ -1, 0) ∧ F 2 = (fun _ ↦ 3, 0) ∧ (F 1).2 ≠ 0 := by
  have := finiteVertices V
  let b : C(ends, Fin 1 → ℝ) := ⟨fun a _ ↦ 2 * (a.val.val : ℝ) - 1, continuous_of_discreteTopology⟩
  have hb : Injective b := by
    intro x y e; apply Subtype.ext; apply Fin.ext
    have h := congrFun e 0; change 2 * (x.val.val : ℝ) - 1 = 2 * (y.val.val : ℝ) - 1 at h
    exact_mod_cast (show (x.val.val : ℝ) = y.val.val by linarith)
  obtain ⟨n, F, he, ha, hz⟩ := exists_relative_closedEmbedding ends b hb
  have x0 : (0 : V) ∈ ends := by change (0 : V) ∈ S; simp [S]
  have x2 : (2 : V) ∈ ends := by change (2 : V) ∈ S; simp [S]
  have x1 : (1 : V) ∉ ends := by change (1 : V) ∉ S; decide
  refine ⟨n, F, he, ?_, ?_, fun e ↦ x1 ((hz _).mp e)⟩
  · rw [show F 0 = _ from ha ⟨0, x0⟩]; congr 1; funext i; norm_num [b]
  · rw [show F 2 = _ from ha ⟨2, x2⟩]; congr 1; funext i; norm_num [b]

-- Empty CW complexes are included: no inhabitant or phantom cell is needed.
example : ∃ n : ℕ, ∃ f : C(Empty, EuclideanSpace ℝ (Fin n)), IsClosedEmbedding f := by
  have := finiteVertices Empty
  exact exists_closedEmbedding Empty

-- These are properties of the original topology; no metric is assumed on X.
example {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] :
    TopologicalSpace.MetrizableSpace X ∧ SecondCountableTopology X := by
  obtain ⟨_, _, he⟩ := exists_closedEmbedding X
  exact ⟨he.isEmbedding.metrizableSpace, he.isEmbedding.secondCountableTopology⟩

-- Repeated boundary values do not get separated by the embedding, but any interior point
-- of the same cell is separated from them. This also detects inadvertent regularity assumptions.
example {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] {n : ℕ} (j : RelCWComplex.cell (univ : Set X) n)
    {z a b : Fin n → ℝ} (hz : z ∈ ball 0 1) (ha : a ∈ sphere 0 1)
    (eq : RelCWComplex.map n j a = RelCWComplex.map n j b) :
    ∃ d : ℕ, ∃ f : C(X, EuclideanSpace ℝ (Fin d)), IsClosedEmbedding f ∧
      f (RelCWComplex.map n j a) = f (RelCWComplex.map n j b) ∧
      f (RelCWComplex.map n j z) ≠ f (RelCWComplex.map n j a) := by
  obtain ⟨d, f, he⟩ := exists_closedEmbedding X
  refine ⟨d, f, he, congrArg f eq, he.injective.ne ?_⟩
  have hp := RelCWComplex.cellFrontier_subset_skeletonLT n j (mem_image_of_mem _ ha)
  exact fun e ↦ (RelCWComplex.disjoint_skeletonLT_openCell (j := j) le_rfl).notMem_of_mem_left hp
    (e ▸ mem_image_of_mem (RelCWComplex.map n j) hz)

end
end MathlibExtTest.FiniteCWEmbedding
