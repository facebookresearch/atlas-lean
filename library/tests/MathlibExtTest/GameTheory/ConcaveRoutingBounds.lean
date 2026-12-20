/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ConcaveRoutingBounds
import Mathlib.Tactic

open MathlibExt.GameTheory.Pigou
open scoped NNReal ENNReal

-- This continuous concave delay has a corner and is constant beyond load one.
private def capped : Latency where
  toFun x := min x 1
  monotone' := fun _ _ h => min_le_min_right _ h
  continuous_toFun := continuous_id.min continuous_const

private theorem cap_apply (x : ℝ≥0) : capped x = min x 1 := rfl

private theorem cap_concave : ConcaveOn ℝ≥0 Set.univ capped :=
  (concaveOn_id (convex_univ ..)).inf (concaveOn_const 1 (convex_univ ..))

-- At unit demand the half split attains the worst factor, despite the nonlinear delay.
example : equilibriumCost capped 1 = 4 / 3 * splitCost capped 1 (1 / 2) := by
  apply (concave_split_equality_iff cap_concave (by norm_num) (by norm_num [cap_apply])
    (by norm_num)).2
  norm_num [cap_apply]

-- With demand two, the same half-of-demand split now sits at the corner and is not extremal.
example : equilibriumCost capped 2 < 4 / 3 * splitCost capped 2 1 := by
  norm_num [equilibriumCost, splitCost, cap_apply]

example : ratio capped 0 0 = 1 := ratio_self ..

-- In the actual two-path routing model a feasible comparison flow can be quite different
-- from the equilibrium; use the network certificate rather than comparing two scalar costs.
open MathlibExt.GameTheory.SelfishRouting MathlibExt.GameTheory.SelfishRouting.RoutingInstance

example (g : Fin 2 → ℝ) (hg : pigou.IsFeasible (fun _ => 1) g) : 3 / 4 ≤ pigou.cost g := by
  have edge (e : Fin 2) : ∃ c : Latency, ConcaveOn ℝ≥0 Set.univ c ∧
      ∀ x : ℝ≥0, pigou.latency e x = c x := by
    fin_cases e
    · let c : Latency := ⟨⟨fun _ => 1, monotone_const⟩, continuous_const⟩
      exact ⟨c, concaveOn_const 1 (convex_univ ..), fun _ => rfl⟩
    · exact ⟨ContinuousOrderHom.id ℝ≥0, concaveOn_id (convex_univ ..), fun _ => rfl⟩
  have h := pigou_isWardrop.cost_le_of_concave edge pigou_isFeasible_wardrop hg
  rw [pigou_cost_wardrop] at h; linarith
