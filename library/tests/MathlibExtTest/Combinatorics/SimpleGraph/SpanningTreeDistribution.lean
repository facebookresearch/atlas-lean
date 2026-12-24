/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreeDistribution

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace MathlibExtTest.SpanningTreeDistribution

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-- Two parallel edges, `0` and `1`, between the two vertices of `Fin 2`. -/
def pair : EdgeIndexedMultigraph (Fin 2) (Fin 2) where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

/-- The spanning trees of `pair` are its single edges. -/
theorem pair_isSpanningTree_iff (T : Finset (Fin 2)) :
    pair.IsSpanningTree (T : Set (Fin 2)) ↔ T.card = 1 := by
  constructor
  · rintro ⟨-, -, h⟩
    simpa using h
  · intro h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    refine ⟨by simp, ?_, by simp⟩
    have hpath : fromEdgeSet (pair.ends '' ((({a} : Finset (Fin 2))) : Set (Fin 2))) =
        pathGraph 2 := by
      ext u v
      rw [Finset.coe_singleton, Set.image_singleton, fromEdgeSet_adj, Set.mem_singleton_iff,
        pathGraph_adj]
      fin_cases u <;> fin_cases v <;> simp [pair]
    rw [hpath]
    exact isTree_pathGraph_add_one 1

/-- The underlying simple graph of `pair` is connected. -/
theorem pair_connected : pair.underlying.Connected := by
  have h : pair.underlying = pathGraph 2 := by
    ext u v
    rw [underlying_adj, pathGraph_adj]
    fin_cases u <;> fin_cases v <;> simp [pair]
  rw [h]
  exact connected_pathGraph_add_one 1

/-- A sum over the four edge sets of `pair`. -/
theorem sum_edgeSets (f : Finset (Fin 2) → ℝ) :
    ∑ T, f T = f ∅ + (f {0} + (f {1} + f {0, 1})) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]

/-- The λ-uniform function of `pair`: the weight of a single edge over the total weight. -/
theorem lambdaUniform_pair (w : Fin 2 → ℝ) (T : Finset (Fin 2)) :
    pair.lambdaUniform w T = if T.card = 1 then (∏ e ∈ T, w e) / (w 0 + w 1) else 0 := by
  have hpair : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [lambdaUniform, Finset.sum_filter, sum_edgeSets]
  simp only [pair_isSpanningTree_iff]
  simp [hpair]

/-- Weights `1` and `2` on the two parallel edges give the single-edge spanning trees `1/3` and
`2/3`. -/
example : pair.lambdaUniform ![1, 2] {0} = 1 / 3 ∧ pair.lambdaUniform ![1, 2] {1} = 2 / 3 := by
  rw [lambdaUniform_pair, lambdaUniform_pair]
  norm_num

/-- The two parallel edges together are not a spanning tree, so they get the value `0`. -/
example (w : Fin 2 → ℝ) : pair.lambdaUniform w {0, 1} = 0 := by
  rw [lambdaUniform_pair]
  simp

/-- With equal weights the λ-uniform function of `pair` is the uniform distribution on its two
spanning trees. -/
theorem lambdaUniform_pair_one (T : Finset (Fin 2)) :
    pair.lambdaUniform (fun _ => 1) T = if T.card = 1 then 1 / 2 else 0 := by
  rw [lambdaUniform_pair]
  norm_num

/-- Marginals `1/2` on both parallel edges: the uniform distribution on the two spanning trees is
the maximum-entropy distribution, since the marginals determine every feasible distribution. -/
example : pair.IsMaxEntropyDistribution (fun _ => 1 / 2) (pair.lambdaUniform fun _ => 1) := by
  refine ⟨⟨fun T => lambdaUniform_nonneg _ (fun _ => zero_le_one) T, fun T hT => ?_,
    sum_lambdaUniform _ pair_connected (fun _ => one_pos), fun e => ?_⟩, ?_⟩
  · simp [lambdaUniform, hT]
  · rw [Finset.sum_filter, sum_edgeSets]
    fin_cases e <;> simp [lambdaUniform_pair_one]
  · intro ν _ hs _ hm
    have h0 := hm 0
    have h1 := hm 1
    rw [Finset.sum_filter, sum_edgeSets] at h0 h1
    have hempty : ν ∅ = 0 := hs ∅ (by rw [pair_isSpanningTree_iff]; decide)
    have hboth : ν {0, 1} = 0 := hs {0, 1} (by rw [pair_isSpanningTree_iff]; decide)
    simp [hboth] at h0 h1
    rw [sum_edgeSets, sum_edgeSets, hempty, hboth, h0, h1]
    simp [lambdaUniform_pair_one]

/-- Marginals `1` on both parallel edges admit no distribution on the spanning trees, since each
spanning tree has a single edge; so no maximum-entropy distribution has these marginals. -/
example (μ : Finset (Fin 2) → ℝ) : ¬pair.IsMaxEntropyDistribution (fun _ => 1) μ := by
  rintro ⟨⟨-, hs, hsum, hm⟩, -⟩
  have h0 := hm 0
  have h1 := hm 1
  rw [Finset.sum_filter, sum_edgeSets] at h0 h1
  rw [sum_edgeSets] at hsum
  have hempty : μ ∅ = 0 := hs ∅ (by rw [pair_isSpanningTree_iff]; decide)
  have hboth : μ {0, 1} = 0 := hs {0, 1} (by rw [pair_isSpanningTree_iff]; decide)
  simp [hempty, hboth] at h0 h1 hsum
  linarith

end MathlibExtTest.SpanningTreeDistribution
