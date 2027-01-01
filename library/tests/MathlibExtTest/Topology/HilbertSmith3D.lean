/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.Topology.HilbertSmith3D

/-!
# Tests for the p-adic Hilbert–Smith theorem in dimension three

The theorem is used in its contrapositive form: a continuous action of the `p`-adic integers on a
connected topological 3-manifold has a nonzero element that acts trivially. This is applied to `ℝ³`
and to the 3-sphere. The last example shows that translations of `ℤ_[p]` on itself form a
continuous faithful action, so the 3-manifold hypotheses cannot be dropped from the theorem.
-/

namespace MathlibExtTest.Topology.HilbertSmith3D

open MathlibExt.Topology.HilbertSmith3DWanted.Topology

/-- A continuous action of `ℤ_[p]` on a connected 3-manifold has a nonzero element that acts
trivially. -/
private theorem exists_ne_zero_forall_vadd_eq (p : ℕ) [Fact p.Prime] (M : Type*)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] :
    ∃ α : ℤ_[p], α ≠ 0 ∧ ∀ x : M, α +ᵥ x = x := by
  by_contra! h
  have : FaithfulVAdd ℤ_[p] M := ⟨fun {a b} hab => by
    by_contra hne
    obtain ⟨x, hx⟩ := h (-b + a) (by rwa [ne_eq, neg_add_eq_zero, eq_comm])
    exact hx (by rw [add_vadd, hab x, neg_vadd_vadd])⟩
  exact hilbert_smith_padic_dimension_three p M

/-- On `ℝ³`, for the prime two. -/
example [Fact (Nat.Prime 2)] [AddAction ℤ_[2] (EuclideanSpace ℝ (Fin 3))]
    [ContinuousVAdd ℤ_[2] (EuclideanSpace ℝ (Fin 3))] :
    ∃ α : ℤ_[2], α ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 3), α +ᵥ x = x :=
  exists_ne_zero_forall_vadd_eq 2 _

/-- On the 3-sphere, for the prime five. -/
example [Fact (Nat.Prime 5)] [AddAction ℤ_[5] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    [ContinuousVAdd ℤ_[5] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] :
    ∃ α : ℤ_[5], α ≠ 0 ∧ ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, α +ᵥ x = x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 <| isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
  exact exists_ne_zero_forall_vadd_eq 5 _

/-- Translations of `ℤ_[p]` on itself form a continuous faithful action. -/
example (p : ℕ) [Fact p.Prime] : FaithfulVAdd ℤ_[p] ℤ_[p] ∧ ContinuousVAdd ℤ_[p] ℤ_[p] :=
  ⟨inferInstance, inferInstance⟩

end MathlibExtTest.Topology.HilbertSmith3D
