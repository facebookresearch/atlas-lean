/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.BoundedComplete

/-!
# Tests for completeness of bounded continuous maps into a closed Euclidean set

* The limit of a `d_∞`-Cauchy sequence is continuous and takes values in the closed set.
* The limit of a constant sequence is the constant term.
-/

namespace MathlibExtTest.Topology.ContinuousMap.BoundedComplete

open Filter _root_.Topology MathlibExt.Topology.ContinuousMap.BoundedComplete
open scoped ENNReal

/-- The limit of a `d_∞`-Cauchy sequence is continuous, takes values in `F` and is a uniform
limit. -/
example {X : Type*} [MetricSpace X] {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsClosed F) (u : ℕ → X → EuclideanSpace ℝ (Fin n)) (hc : ∀ k, Continuous (u k))
    (hmem : ∀ k x, u k x ∈ F) (hb : ∀ k, ∃ C : ℝ, ∀ x, ‖u k x‖ ≤ C)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, (⨆ x, ‖u j x - u k x‖ₑ) < ε) :
    ∃ g : X → EuclideanSpace ℝ (Fin n), Continuous g ∧ (∀ x, g x ∈ F) ∧
      TendstoUniformly u g atTop := by
  obtain ⟨g, ⟨hg, hgF, -⟩, hu, -⟩ :=
    boundedContinuousMaps_complete hF u (fun k => ⟨hc k, hmem k, hb k⟩) hcauchy
  exact ⟨g, hg, hgF, hu⟩

/-- The limit of a constant sequence is its constant term. -/
example {X : Type*} [MetricSpace X] {n : ℕ} (f : X → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ∃ g : X → EuclideanSpace ℝ (Fin n), TendstoUniformly (fun _ : ℕ => f) g atTop ∧
      ∀ x, g x = f x := by
  obtain ⟨g, -, hu, -⟩ := boundedContinuousMaps_complete isClosed_univ (fun _ : ℕ => f)
    (fun _ => ⟨hf, fun _ => Set.mem_univ _, hb⟩) (fun ε hε => ⟨0, fun _ _ _ _ => by simpa using hε⟩)
  exact ⟨g, hu, fun x => tendsto_nhds_unique (hu.tendsto_at x) tendsto_const_nhds⟩

end MathlibExtTest.Topology.ContinuousMap.BoundedComplete
