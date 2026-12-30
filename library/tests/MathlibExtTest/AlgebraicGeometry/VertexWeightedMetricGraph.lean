/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for metric multigraphs

The theta graph tests parallel incidences, the Euler count, and nonzero genus weights.
A loop with a bridge tests unequal vertex degrees. A single loop tests both the small-star
metric and a shortcut beyond its radius, and admits a singleton model at an interior point.
-/

open WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
open scoped NNReal

noncomputable section

private noncomputable abbrev theta : WeightedMultigraph where
  vertexCount := 2
  edgeCount := 3
  nonempty := by decide
  source := fun _ => 0
  target := fun _ => 1
  length := fun _ => 1
  length_pos := fun _ => zero_lt_one
  connected u v := by
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl

local instance thetaMetric : MetricSpace (vertexWeightedMetricGraph theta).Point :=
  (vertexWeightedMetricGraph theta).metric

example : theta.betti = 2 := rfl

example : (theta.betti : ℤ) = (theta.edgeCount : ℤ) - theta.vertexCount + 1 :=
  (vertexWeightedMetricGraph theta).euler_characteristic

example : HasValence _ ((vertexWeightedMetricGraph theta).presentation.quotient (.inl 0)) 3 := by
  have h := (vertexWeightedMetricGraph theta).presentation.valence_at_vertex 0
  convert h using 1
  rw [Nat.card_eq_fintype_card]
  decide

private noncomputable abbrev loopWithBridge : WeightedMultigraph where
  vertexCount := 2
  edgeCount := 2
  nonempty := by decide
  source := fun _ => 0
  target := id
  length := fun _ => 1
  length_pos := fun _ => zero_lt_one
  connected u v := by
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl

private noncomputable abbrev bridge := vertexWeightedMetricGraph loopWithBridge

local instance bridgeMetric : MetricSpace bridge.Point := bridge.metric

example : HasValence _ (bridge.presentation.quotient (.inl 0)) 3 ∧
    HasValence _ (bridge.presentation.quotient (.inl 1)) 1 := by
  constructor
  · have hd : Nat.card (HalfEdge loopWithBridge 0) = 3 := by rw [Nat.card_eq_fintype_card]; decide
    simpa only [hd] using bridge.presentation.valence_at_vertex 0
  · have hd : Nat.card (HalfEdge loopWithBridge 1) = 1 := by rw [Nat.card_eq_fintype_card]; decide
    simpa only [hd] using bridge.presentation.valence_at_vertex 1

private noncomputable abbrev loopGraph : WeightedMultigraph where
  vertexCount := 1
  edgeCount := 1
  nonempty := by decide
  source := fun _ => 0
  target := fun _ => 0
  length := fun _ => 10
  length_pos := fun _ => by norm_num
  connected u v := Subsingleton.elim u v ▸ Relation.ReflTransGen.refl

local instance loopMetric : MetricSpace (vertexWeightedMetricGraph loopGraph).Point :=
  (vertexWeightedMetricGraph loopGraph).metric

example : HasValence _
    ((vertexWeightedMetricGraph loopGraph).presentation.quotient (.inl 0)) 2 := by
  have h := (vertexWeightedMetricGraph loopGraph).presentation.valence_at_vertex 0
  convert h using 1
  rw [Nat.card_eq_fintype_card]
  decide

private theorem loop_chart {s : ℝ} (hs : s ∈ Set.Icc 0 (loopGraph.length 0)) :
    (vertexWeightedMetricGraph loopGraph).presentation.onEdge 0 ⟨s, hs⟩ =
      Realization.chart (G := loopGraph) 0 s := (Realization.chart_eq hs).symm

-- Outside the quarter-radius star, travelling directly across the middle beats the route
-- of length eight through the vertex. Within the quarter-radius star its two arms add.
example : dist
    ((vertexWeightedMetricGraph loopGraph).presentation.onEdge 0 ⟨4, by norm_num [loopGraph]⟩)
    ((vertexWeightedMetricGraph loopGraph).presentation.onEdge 0 ⟨6, by norm_num [loopGraph]⟩) =
    2 := by
  rw [loop_chart, loop_chart]
  exact (Realization.interior_pair_dist (G := loopGraph) 0 5 (s := 4) (t := 6)
    (by norm_num [loopGraph]) (by norm_num [loopGraph])).trans (by norm_num)

example : dist
    ((vertexWeightedMetricGraph loopGraph).presentation.onEdge 0 ⟨1, by norm_num [loopGraph]⟩)
    ((vertexWeightedMetricGraph loopGraph).presentation.onEdge 0 ⟨9, by norm_num [loopGraph]⟩) =
    2 := by
  rw [loop_chart, loop_chart]
  have h := Realization.arm_pair_dist (G := loopGraph) 0 (c := 10) (r := 2) (by norm_num)
    (fun _ => le_rfl) (by norm_num) (.inl ⟨0, rfl⟩) (.inr ⟨0, rfl⟩) (s := 1) (t := 1)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  norm_num [Realization.arm, loopGraph] at h
  exact h

private noncomputable abbrev core := vertexWeightedMetricGraph theta

private noncomputable abbrev origin : core.Point := core.presentation.quotient (.inl 0)

private noncomputable abbrev attached : Fin 2 → core.Point := fun _ => origin

private noncomputable abbrev leg := core.legs 2 attached

example : dist (leg.quotient (.inr (0, 3))) (leg.quotient (.inr (1, 5))) = 8 := by
  change dist (RaySpace.mk attached (.inr (0, 3))) (RaySpace.mk attached (.inr (1, 5))) = 8
  rw [RaySpace.dist_distinct_rays attached (by decide)]
  norm_num [attached]

example : ¬ CompactSpace leg.Point := leg.noncompact (by decide)

private noncomputable def weighted : VertexWeightedGraph core.Point 2 attached leg where
  genus := Finsupp.single (leg.core origin) 3
  support_core x hx := by
    classical
    have he : x = leg.core origin := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hx) (Finsupp.single_eq_of_ne h)
    exact ⟨origin, he.symm⟩

example : weighted.totalGenus core.presentation = 5 := by
  rw [core.weighted_total_genus]
  change 2 + (Finsupp.single (leg.core origin) 3 : leg.Point →₀ ℕ).sum (fun _ k => k) = 5
  simp

-- A circle can have its only vertex moved to what was formerly an interior coordinate.
private noncomputable abbrev circle := vertexWeightedMetricGraph loopGraph

example : ∃ (H : WeightedMultigraph) (Q : CorePresentation H circle.Point),
    Q.vertices = {Realization.chart (G := loopGraph) 0 4} ∧ H.betti = 1 := by
  suffices h : IsModel circle.Point {Realization.chart (G := loopGraph) 0 4} by
    obtain ⟨H, Q, hQ⟩ := circle.model_exists _ h
    exact ⟨H, Q, hQ, (circle.model_independent H Q).trans rfl⟩
  refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, fun x _ => ?_⟩
  rcases Realization.cases_point (G := loopGraph) x with ⟨v, rfl⟩ | ⟨e,t,ht,ht',rfl⟩
  · have hd : Nat.card (HalfEdge loopGraph v) = 2 := by
      fin_cases v
      rw [Nat.card_eq_fintype_card]
      decide
    exact hd ▸ Realization.vertex_valence (G := loopGraph) v
  · exact Realization.interior_valence e t ht ht'
