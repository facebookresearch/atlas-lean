/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytopeConvexHull

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace MathlibExtTest.SpanningTreePolytopeConvexHull

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-- Two parallel edges, indexed by `Bool`, between the two vertices of `Fin 2`. -/
def parallel : EdgeIndexedMultigraph (Fin 2) Bool where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

/-- The underlying simple graph of `parallel` is connected. -/
theorem parallel_connected : parallel.underlying.Connected := by
  have h : parallel.underlying.Adj 0 1 := parallel.underlying_adj.mpr ⟨true, rfl⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl _
  · exact h.reachable

/-- `parallel` has two vertices. -/
theorem two_le_card : 2 ≤ Fintype.card (Fin 2) := by
  simp

/-- No edge lies within a nonempty proper vertex set of `parallel`. -/
private theorem edgesWithin_eq_empty {S : Set (Fin 2)} (hS : S ⊂ Set.univ) :
    parallel.edgesWithin S = ∅ := by
  ext e
  simp only [edgesWithin, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  apply hS.ne
  ext v
  simp only [Set.mem_univ, iff_true]
  apply h
  rw [inc_iff]
  fin_cases v <;> simp [parallel]

/-- Weight `1/2` on each of the two parallel edges is a convex combination of spanning-tree
indicator vectors. -/
example : (fun _ ↦ (1 / 2 : ℝ)) ∈ convexHull ℝ
    ((fun T : Set Bool ↦ T.indicator (fun _ ↦ (1 : ℝ))) ''
      {T | parallel.IsSpanningTree T}) := by
  rw [← (spanningTreePolytope_eq_convexHull parallel parallel_connected two_le_card).1]
  refine ⟨fun _ ↦ by norm_num, ?_, ?_⟩
  · simp [edgeSum]
    norm_num
  · intro S hS hSu
    rw [edgesWithin_eq_empty hSu]
    have h1 : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).2 hS
    simpa [edgeSum] using h1

/-- Weight `1` on both parallel edges is not a convex combination of spanning-tree indicator
vectors: it has total weight `2`, not `|V| - 1 = 1`. -/
example : (fun _ ↦ (1 : ℝ)) ∉ convexHull ℝ
    ((fun T : Set Bool ↦ T.indicator (fun _ ↦ (1 : ℝ))) ''
      {T | parallel.IsSpanningTree T}) := by
  rw [← (spanningTreePolytope_eq_convexHull parallel parallel_connected two_le_card).1]
  rintro ⟨-, h, -⟩
  simp [edgeSum] at h
  norm_num at h

/-- With costs `1` and `2` on the two parallel edges, every point of the polytope costs at
least `1`, the cost of the cheaper one-edge spanning tree. -/
example : ∀ z ∈ parallel.spanningTreePolytope,
    1 ≤ ∑ e, (if e then (1 : ℝ) else 2) * z e := by
  obtain ⟨T, hT, -, hlp⟩ := (spanningTreePolytope_eq_convexHull parallel parallel_connected
    two_le_card).2.2 fun e ↦ if e then (1 : ℝ) else 2
  intro z hz
  have hle := hlp.2 ⟨z, hz, rfl⟩
  have h1 : T.ncard = 1 := by simpa using hT.2.2
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp h1
  have hcost : edgeSum (fun e ↦ if e then (1 : ℝ) else 2) {b} = if b then 1 else 2 := by
    simp [edgeSum]
  rw [hcost] at hle
  cases b <;> simp at hle ⊢ <;> linarith

end MathlibExtTest.SpanningTreePolytopeConvexHull
