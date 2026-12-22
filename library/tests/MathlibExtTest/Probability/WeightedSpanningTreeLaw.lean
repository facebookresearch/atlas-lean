/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.WeightedSpanningTreeLaw
public import MathlibExtTest.Combinatorics.EndpointMapMultigraph.SpanningTree

@[expose] public section

namespace EndpointMapMultigraphWeightedSpanningTreeLawTest

open EndpointMapMultigraph EndpointMapMultigraphSpanningTreeTest

/-! ### Two parallel edges and a loop

The network of `EndpointMapMultigraphSpanningTreeTest`: edges `0` and `1` join the vertices `0`
and `1`, and edge `2` is a loop at `0`. -/

theorem connected_parallel : (underlyingGraph p₁ p₂).Connected := by
  have h01 := (underlyingGraph_adj_of_ne p₁ p₂ (e := 0) (by decide)).reachable
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  all_goals first | exact SimpleGraph.Reachable.refl _ | exact h01 | exact h01.symm

/-- Conductances `1` and `2` on the parallel edges and `5` on the loop. -/
abbrev weights : Fin 3 → ℝ := ![1, 2, 5]

theorem weights_pos : ∀ e, 0 < weights e := by
  intro e
  fin_cases e <;> norm_num

/-- The normalizer is `1 + 2 = 3`: the loop is in no spanning tree. -/
theorem normalizer_parallel : ∑ t ∈ spanningTrees p₁ p₂, ∏ e ∈ t, weights e = 3 := by
  rw [spanningTrees_parallel, Finset.sum_pair (by decide)]
  norm_num

theorem mem_zero : ({0} : Finset (Fin 3)) ∈ spanningTrees p₁ p₂ := by
  rw [spanningTrees_parallel]
  simp

theorem mem_one : ({1} : Finset (Fin 3)) ∈ spanningTrees p₁ p₂ := by
  rw [spanningTrees_parallel]
  simp

/-- The edge of conductance `1` is the spanning tree with probability `1 / 3`. -/
example : weightedSpanningTreeLaw p₁ p₂ connected_parallel weights weights_pos ⟨{0}, mem_zero⟩ =
    ENNReal.ofReal (1 / 3) := by
  rw [weightedSpanningTreeLaw_apply, normalizer_parallel]
  simp

/-- The parallel edge of conductance `2` is the spanning tree with probability `2 / 3`. -/
example : weightedSpanningTreeLaw p₁ p₂ connected_parallel weights weights_pos ⟨{1}, mem_one⟩ =
    ENNReal.ofReal (2 / 3) := by
  rw [weightedSpanningTreeLaw_apply, normalizer_parallel]
  simp

/-- With unit conductances, the normalizer counts the two spanning trees. -/
theorem normalizer_unit : ∑ t ∈ spanningTrees p₁ p₂, ∏ _e ∈ t, (1 : ℝ) = 2 := by
  rw [spanningTrees_parallel, Finset.sum_pair (by decide)]
  norm_num

/-- With unit conductances, the spanning tree `{0}` has probability `1 / 2`. -/
example : weightedSpanningTreeLaw p₁ p₂ connected_parallel (fun _ => 1) (fun _ => one_pos)
    ⟨{0}, mem_zero⟩ = ENNReal.ofReal (1 / 2) := by
  rw [weightedSpanningTreeLaw_apply, normalizer_unit]
  simp

/-- With unit conductances, the spanning tree `{1}` has probability `1 / 2`. -/
example : weightedSpanningTreeLaw p₁ p₂ connected_parallel (fun _ => 1) (fun _ => one_pos)
    ⟨{1}, mem_one⟩ = ENNReal.ofReal (1 / 2) := by
  rw [weightedSpanningTreeLaw_apply, normalizer_unit]
  simp

/-! ### One vertex with a loop -/

theorem connected_point :
    (underlyingGraph (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0)).Connected :=
  SimpleGraph.IsTree.of_subsingleton.connected

theorem mem_point :
    (∅ : Finset (Fin 1)) ∈ spanningTrees (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) := by
  rw [spanningTrees_point]
  simp

/-- On a single vertex, the normalizer is the empty product `1`. -/
theorem normalizer_point (c : Fin 1 → ℝ) :
    ∑ t ∈ spanningTrees (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0), ∏ e ∈ t, c e = 1 := by
  rw [spanningTrees_point]
  simp

/-- On a single vertex, the empty edge set has probability `1`, for any positive conductance of
the loop there. -/
example (c : Fin 1 → ℝ) (hc : ∀ e, 0 < c e) :
    weightedSpanningTreeLaw (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) connected_point c hc
      ⟨∅, mem_point⟩ = 1 := by
  rw [weightedSpanningTreeLaw_apply, normalizer_point]
  simp

end EndpointMapMultigraphWeightedSpanningTreeLawTest
