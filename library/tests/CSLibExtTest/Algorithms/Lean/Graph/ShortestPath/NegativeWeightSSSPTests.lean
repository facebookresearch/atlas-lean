/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.NegativeWeightSSSP

/-!
# Tests for negative-weight single-source shortest paths

* A vertex that is not reachable is at distance `+∞`.
* A vertex on a cycle of negative weight is at distance `-∞` from itself.
* A cycle of negative weight is a valid answer.
* A single edge is a shortest-path tree, at distances `0` and `-1`, and so is the empty tree of the
  empty graph.
-/

namespace Cslib.Algorithms.Lean.NegativeWeightSSSPTests

open Cslib.Algorithms.Lean.BellmanFord Cslib.Algorithms.Lean.NegativeWeightSSSP

-- With no edges, the vertex `1` is not reachable from `0`, so it is at distance `+∞`.
example : distance ([] : List (Edge 2)) 0 1 = ⊤ := by
  refine iInf_eq_top.2 fun path => iInf_eq_top.2 fun h => ?_
  rcases path with _ | ⟨edge, rest⟩
  · exact absurd h.2.2 (by decide)
  · exact absurd (h.1 edge (by simp)) (by simp)

-- The loop at `0` of weight `-1`.
private def loop : Edge 1 := ⟨0, 0, -1⟩

private theorem isWeightedPath_replicate (k : ℕ) :
    IsWeightedPath [loop] 0 0 (List.replicate (k + 1) loop) := by
  refine ⟨fun edge h => by simp [List.eq_of_mem_replicate h], ?_, ?_⟩
  · exact List.isChain_replicate_of_rel _ rfl
  · show loop.source = 0 ∧ (List.replicate (k + 1) loop).getLast?.map Edge.target = some 0
    refine ⟨rfl, ?_⟩
    rw [List.getLast?_replicate]
    simp [loop]

-- Going around the loop `k + 1` times weighs `-(k + 1)`, so `0` is at distance `-∞` from itself.
example : distance [loop] 0 0 = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun x => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (-x)
  refine lt_of_le_of_lt (iInf₂_le (List.replicate (k + 1) loop) (isWeightedPath_replicate k)) ?_
  have hw : pathWeight (List.replicate (k + 1) loop) = -((k : ℤ) + 1) := by
    simp [pathWeight, loop]
  rw [hw, EReal.coe_lt_coe_iff]
  push_cast
  linarith

-- The loop is a directed cycle of negative weight, a valid answer for `W = 2`.
example : IsNegativeWeightSSSPAnswer 2 le_rfl [loop] (by simp) (by simp [loop]) 0
    (.inr [loop]) := by
  refine ⟨by simp, ⟨0, by simpa using isWeightedPath_replicate 0⟩, by simp, by decide⟩

-- With no edges, the empty tree is a shortest-path tree rooted at `0`, at distance `0` from itself.
example : IsShortestPathTree ([] : List (Edge 1)) 0 [] := by
  have hwalk : ∀ v (path : List (Edge 1)), IsWeightedPath [] 0 v path → path = [] := by
    intro v path h
    rcases path with _ | ⟨edge, rest⟩
    · rfl
    · exact absurd (h.1 edge (by simp)) (by simp)
  have hdist : distance ([] : List (Edge 1)) 0 0 = 0 := by
    refine le_antisymm ?_ ?_
    · unfold distance
      refine (iInf₂_le ([] : List (Edge 1)) ⟨by simp, by simp, rfl⟩).trans ?_
      simp [pathWeight]
    · unfold distance
      refine le_iInf₂ fun path h => ?_
      simp [hwalk 0 path h, pathWeight]
  refine ⟨by simp, by simp, by simp, by simp,
    fun v _ => ⟨[], by simp, by simp, Subsingleton.elim _ _⟩, fun v path h => ?_⟩
  obtain rfl := hwalk v path ((by simpa using h) : IsWeightedPath [] 0 v path)
  rw [Subsingleton.elim v 0, hdist]
  simp [pathWeight]

-- The edge from `0` to `1` of weight `-1`.
private def arc : Edge 2 := ⟨0, 1, -1⟩

-- The walks from `0` along the single edge are the empty walk and the edge itself.
private theorem walks_arc {v : Fin 2} {path : List (Edge 2)}
    (h : IsWeightedPath [arc] 0 v path) : (path = [] ∧ v = 0) ∨ (path = [arc] ∧ v = 1) := by
  rcases path with _ | ⟨e, rest⟩
  · exact Or.inl ⟨rfl, h.2.2.symm⟩
  · have he : e = arc := by simpa using h.1 e (by simp)
    subst he
    rcases rest with _ | ⟨f, rest⟩
    · refine Or.inr ⟨rfl, ?_⟩
      have h2 := h.2.2.2
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h2
      exact h2.symm
    · have hf : f = arc := by simpa using h.1 f (by simp)
      subst hf
      have h1 := h.2.1
      simp [arc] at h1

private theorem isWeightedPath_nil : IsWeightedPath [arc] 0 0 [] := ⟨by simp, by simp, rfl⟩

private theorem isWeightedPath_arc : IsWeightedPath [arc] 0 1 [arc] :=
  ⟨by simp, by simp, rfl, rfl⟩

private theorem distance_arc_zero : distance [arc] 0 0 = 0 := by
  unfold distance
  refine le_antisymm ((iInf₂_le [] isWeightedPath_nil).trans (by simp [pathWeight])) ?_
  refine le_iInf₂ fun path h => ?_
  rcases walks_arc h with ⟨rfl, -⟩ | ⟨-, h01⟩
  · simp [pathWeight]
  · exact absurd h01 (by decide)

private theorem distance_arc_one : distance [arc] 0 1 = ((-1 : ℝ) : EReal) := by
  unfold distance
  refine le_antisymm ((iInf₂_le [arc] isWeightedPath_arc).trans (by simp [pathWeight, arc])) ?_
  refine le_iInf₂ fun path h => ?_
  rcases walks_arc h with ⟨-, h10⟩ | ⟨rfl, -⟩
  · exact absurd h10 (by decide)
  · simp [pathWeight, arc]

-- The single edge is a shortest-path tree rooted at `0`: its tree paths weigh `0` and `-1`.
example : IsShortestPathTree [arc] 0 [arc] := by
  refine ⟨fun e he => he, by simp [arc], by simp, fun e he => ?_, fun v hv => ?_,
    fun v path h => ?_⟩
  · obtain rfl : e = arc := by simpa using he
    exact ⟨[], isWeightedPath_nil⟩
  · obtain ⟨path, hpath⟩ := hv
    exact ⟨path, hpath⟩
  · rcases walks_arc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [distance_arc_zero]; simp [pathWeight]
    · rw [distance_arc_one]; simp [pathWeight, arc]

end Cslib.Algorithms.Lean.NegativeWeightSSSPTests
