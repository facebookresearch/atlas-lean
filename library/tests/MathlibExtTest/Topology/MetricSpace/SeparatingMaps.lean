/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.SeparatingMaps
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

universe u v

-- An indexed family in an independent universe, with separation stated contrapositively.
example {X : Type u} [MetricSpace X] (Y : ℝ → Type v) [∀ ε, MetricSpace (Y ε)]
    (P : ∀ ε, X → Y ε) (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε)
    (hb : ∀ ε > 0, TotallyBounded (Set.range (P ε)))
    (hsep : ∀ ε > 0, ∀ x y, ε ≤ dist x y → δ ε ≤ dist (P ε x) (P ε y)) :
    TotallyBounded (Set.univ : Set X) := by
  apply Metric.totallyBounded_of_separating_maps.{u, v}
  intro ε hε
  refine ⟨Y ε, inferInstance, P ε, δ ε, hδ ε hε, hb ε hε, ?_⟩
  intro x y h
  exact lt_of_not_ge fun hxy => (not_le_of_gt h) (hsep ε hε x y hxy)

-- No source point is available to serve as a default preimage.
example : TotallyBounded (Set.univ : Set Empty) := by
  apply Metric.totallyBounded_of_separating_maps.{0, 0}
  intro ε hε
  exact ⟨Unit, inferInstance, fun _ => (), ε, hε,
    Set.finite_range_const.totallyBounded, fun x => nomatch x⟩

-- On the unit interval, discard all information above diameter one. At finer scales the
-- inclusion has infinite range in the real line and the threshold equals the resolution.
example : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
  apply Metric.totallyBounded_of_separating_maps.{0, 0}
  intro ε hε
  by_cases h : 1 < ε
  · refine ⟨Unit, inferInstance, fun _ => (), 1, zero_lt_one, ?_, ?_⟩
    · exact Set.finite_range_const.totallyBounded
    intro x y _
    refine lt_of_le_of_lt ?_ h
    change dist (x : ℝ) (y : ℝ) ≤ 1
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨(sub_le_self _ y.property.1).trans x.property.2,
      (sub_le_self _ x.property.1).trans y.property.2⟩
  refine ⟨ℝ, inferInstance, Subtype.val, ε, hε, ?_, fun _ _ hxy => hxy⟩
  rw [Subtype.range_val]
  exact isCompact_Icc.totallyBounded

-- At resolution one, replacing the strict image test with a closed one fails at the endpoints.
example : ¬ (∀ x y : Set.Icc (0 : ℝ) 1, dist (x : ℝ) (y : ℝ) ≤ 1 → dist x y < 1) := by
  let a : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hd : dist (a : ℝ) (b : ℝ) = 1 := by
    change dist (1 : ℝ) 0 = 1
    rw [Real.dist_eq, sub_zero, abs_one]
  intro h
  exact (not_lt_of_ge hd.ge) (h a b hd.le)
