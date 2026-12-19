/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AverageRoutingRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.SelfishRouting Finset
open MathlibExt.GameTheory.SelfishRouting.RoutingInstance
open scoped BigOperators

private def roads : RoutingInstance Bool Unit Bool where
  commodity := fun _ => ()
  edges := fun p => {p}
  latency e x := if e then x else 1

private theorem card_eq (a : Bool) :
    (({true, false} : Finset Bool).filter fun x => x = a).card = 1 := by cases a <;> decide

private def trips (day p : Bool) : ℝ := if day = p then 1 else 0

private theorem feasible (t : Bool) : roads.IsFeasible (fun _ => 1) (trips t) := by
  refine ⟨fun p => by cases t <;> cases p <;> norm_num [trips], ?_⟩
  intro i; cases i; cases t <;> norm_num [trips, roads, Fintype.sum_bool]

-- All traffic takes one road per day. Fixed-route regret is 1/2 but the incentive gap at the
-- mean is only 1/4: the other 1/4 comes from the load variation on the increasing-latency edge.
example : (𝔼 t, roads.cost (trips t)) = 1 ∧ roads.cost (timeMean trips) = 3 / 4 ∧
    (𝔼 t, roads.pathLatency (trips t) true) = 1 / 2 ∧
    (𝔼 t, roads.pathLatency (trips t) false) = 1 := by
  norm_num [cost, pathLatency, edgeFlow, timeMean, roads, trips, expect_eq_sum_div_card,
    Fintype.sum_bool, card_eq]

example : ∃ p, roads.pathLatency (timeMean trips) p < roads.cost (timeMean trips) := by
  use true; norm_num [cost, pathLatency, edgeFlow, timeMean, roads, trips,
    expect_eq_sum_div_card, Fintype.sum_bool, card_eq]

-- A zero-slope edge may fluctuate without any cost discrepancy.
example (f : Bool → Bool → ℝ) (N : RoutingInstance Bool Unit Bool)
    (h : ∀ e x, N.latency e x = 1) : (𝔼 t, N.cost (f t)) = N.cost (timeMean f) := by
  exact (N.mean_cost_eq_iff f (a := fun _ => 0) (b := fun _ => 1) (by simp)
    (by simpa using h)).mpr (by simp)

example : roads.IsFeasible (fun _ => 1) (timeMean trips) := by
  have h := mean_flow_incentive roads trips feasible (a := fun e => if e then 1 else 0)
    (b := fun e => if e then 0 else 1) (by intro e; cases e <;> norm_num)
    (by intro e x; cases e <;> simp [roads])
  exact (h _ le_rfl).1
