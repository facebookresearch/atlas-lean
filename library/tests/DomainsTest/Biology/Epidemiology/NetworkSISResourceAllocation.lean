/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NetworkSISResourceAllocation

/-! # Tests for linear cost-to-go bounds and convex resource allocation in network SIS -/

-- A single node with no edges: the stage map and the linearization, a cost-to-go certificate
-- for one stage, the resulting risk bound for the nonlinear and linear dynamics, and the
-- convexity of the transformed feasible set.

namespace DomainsTest.Biology.Epidemiology.NetworkSISResourceAllocation

open Domains.Biology.Epidemiology.NetworkSISResourceAllocation Matrix

/-- One node, no edges, time step `1/2`, unit cost and discount factor `1/2`. -/
noncomputable def N₁ : Network (Fin 1) :=
  ⟨∅, 1 / 2, by norm_num, fun _ => 1, fun _ => zero_le_one, 1 / 2, by norm_num, by norm_num⟩

/-- With no edges the linearization at recovery rate `1` is the scalar `1 - h = 1/2`. -/
example : linearization (∅ : Finset (Fin 1 × Fin 1)) (1 / 2) (fun _ => 0) (fun _ => 1) 0 0 =
    1 / 2 := by
  rw [linearization_eq]
  simp [spread_apply]
  norm_num

/-- With three stages, time `2` is in stage `2` and time `6` in stage `3`, whose rates persist. -/
example : stageOf 3 1 = 1 ∧ stageOf 3 5 = 2 ∧ nextStage (2 : Fin 3) = 2 := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [stageOf_val]
    rfl
  · rw [stageOf_val]
    rfl
  · rw [nextStage_eq, stageOf_val]
    rfl

/-- The constant vector `p = 4/3` is a certificate for one stage with recovery rate `1`:
`4/3 ≥ 1 + (1/2) (4/3) (1/2)`. -/
private theorem isCostToGo_N₁ :
    IsCostToGo (K := 1) N₁.edges N₁.h N₁.C N₁.α (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 4 / 3) := by
  rw [isCostToGo_iff]
  intro s i
  refine ⟨by norm_num, ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [N₁, linearization_eq, spread_apply, Matrix.vecMul, dotProduct]
  norm_num

private theorem not_edge_N₁ (e : N₁.edges) : False := by
  have h := e.2
  simp [N₁] at h

/-- Hence the risk of the nonlinear dynamics, and of the linear dynamics, is at most `p¹ x¹`. -/
example (x y : ℕ → Fin 1 → ℝ) (hx0 : ∀ i, x 0 i ∈ Set.Icc 0 1)
    (hx : ∀ m, x (m + 1) = step N₁.edges N₁.h (fun _ => 0) (fun _ => 1) (x m))
    (hy0 : ∀ i, 0 ≤ y 0 i)
    (hy : ∀ m, y (m + 1) = linearization N₁.edges N₁.h (fun _ => 0) (fun _ => 1) *ᵥ y m) :
    ∑' m, N₁.α ^ (m + 1) * (N₁.C ⬝ᵥ x m) ≤ (fun _ => (4 / 3 : ℝ)) ⬝ᵥ x 0 ∧
      ∑' m, N₁.α ^ (m + 1) * (N₁.C ⬝ᵥ y m) ≤ (fun _ => (4 / 3 : ℝ)) ⬝ᵥ y 0 := by
  have hb := costToGo_bound N₁ (fun _ e => (not_edge_N₁ e).elim) (fun _ _ => one_pos)
    (fun _ _ => by norm_num [N₁]) (fun _ i => by simp [N₁, spread_apply]) isCostToGo_N₁
  exact ⟨(hb.1 x hx0 hx).2, (hb.2 y hy0 hy).2⟩

/-- The transformed feasible set of any allocation data is convex when `h Δ̄ < 1`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} [NeZero K] (N : Network ι)
    (A : Allocation N.edges K) (hΔ : N.h * A.Δ < 1) : Convex ℝ (A.feasible N.h N.C N.α) :=
  (convex_reformulation N A hΔ).2.2.2.1

end DomainsTest.Biology.Epidemiology.NetworkSISResourceAllocation
