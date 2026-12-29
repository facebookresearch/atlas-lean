/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Weighted walk distance in a simple graph

A walk's weight is the sum of its nonnegative edge weights, with multiplicity.
The weighted distance is the infimum of these sums and is infinite on unreachable pairs.

Promoted from an earlier FormalizedPapers formalization of Duan and Ren's
*Maintaining Exact Distances under Multiple Edge Failures*. The triangle inequality
uses the infimum argument from the formalization of Bodwin, Dinitz and Nazari's
*Epic Fail: Emulators can tolerate polynomially many edge faults for free*.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace SimpleGraph

/-- The sum of the weights of the edges of a walk, counting repeated traversals. -/
def Walk.weight {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : Sym2 V → ℝ≥0) (p : G.Walk u v) : ℝ≥0 := (p.edges.map w).sum

/-- The empty walk has weight zero. -/
@[simp] theorem Walk.weight_nil {V : Type*} {G : SimpleGraph V}
    {u : V} (w : Sym2 V → ℝ≥0) :
    (Walk.nil : G.Walk u u).weight w = 0 := rfl

/-- Prepending an edge adds its weight. -/
@[simp] theorem Walk.weight_cons {V : Type*} {G : SimpleGraph V}
    {u x v : V} (w : Sym2 V → ℝ≥0) (h : G.Adj u x) (p : G.Walk x v) :
    (p.cons h).weight w = w s(u, x) + p.weight w := rfl

/-- Appending walks adds their weights. -/
@[simp] theorem Walk.weight_append {V : Type*} {G : SimpleGraph V}
    {u x v : V} (w : Sym2 V → ℝ≥0) (p : G.Walk u x) (q : G.Walk x v) :
    (p.append q).weight w = p.weight w + q.weight w := by
  simp [Walk.weight]

/-- Reversal preserves weight because the edges are unordered pairs. -/
@[simp] theorem Walk.weight_reverse {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : Sym2 V → ℝ≥0) (p : G.Walk u v) :
    p.reverse.weight w = p.weight w := by
  simp [Walk.weight, List.map_reverse]

/-- Appending an edge adds its weight. -/
@[simp] theorem Walk.weight_concat {V : Type*} {G : SimpleGraph V}
    {u x v : V} (w : Sym2 V → ℝ≥0) (p : G.Walk u x) (h : G.Adj x v) :
    (p.concat h).weight w = p.weight w + w s(x, v) := by
  simp [Walk.weight]

/-- The infimum of walk weights between two vertices, with value `⊤` if there is no walk. -/
noncomputable def weightedDist {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0)
    (u v : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk u v, (p.weight w : ℝ≥0∞)

/-- The weighted distance is bounded above by the weight of any connecting walk. -/
theorem weightedDist_le_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : Sym2 V → ℝ≥0) (p : G.Walk u v) :
    G.weightedDist w u v ≤ (p.weight w : ℝ≥0∞) :=
  iInf_le _ p

/-- The weighted distance from a vertex to itself is zero.

Source: derived here. -/
@[simp] theorem weightedDist_self {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) (u : V) :
    G.weightedDist w u u = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using weightedDist_le_walk w (Walk.nil : G.Walk u u))

/-- Weighted distance is symmetric: the weighted distance from $u$ to $v$ equals the weighted
distance from $v$ to $u$.

Source: derived here. -/
theorem weightedDist_comm {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) (u v : V) :
    G.weightedDist w u v = G.weightedDist w v u :=
  le_antisymm (le_iInf fun p => by simpa using weightedDist_le_walk w p.reverse)
    (le_iInf fun p => by simpa using weightedDist_le_walk w p.reverse)

/-- Weighted distance is infinite exactly when the second vertex is unreachable from the first. -/
theorem weightedDist_eq_top_iff {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : Sym2 V → ℝ≥0) :
    G.weightedDist w u v = ⊤ ↔ ¬G.Reachable u v := by
  constructor
  · intro h ⟨p⟩
    have hp := weightedDist_le_walk w p
    rw [h] at hp
    exact ENNReal.coe_ne_top (top_le_iff.mp hp)
  · intro h
    exact top_unique (le_iInf fun p => (h ⟨p⟩).elim)

/-- On a finite vertex type, every reachable pair has a walk attaining the weighted distance. -/
theorem Reachable.exists_walk_weight_eq_weightedDist {V : Type*} {G : SimpleGraph V}
    {u v : V} [Finite V] (h : G.Reachable u v) (w : Sym2 V → ℝ≥0) :
    ∃ p : G.Walk u v, (p.weight w : ℝ≥0∞) = G.weightedDist w u v := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨q⟩ := h
  have hs : (Set.univ : Set (G.Path u v)).Nonempty := ⟨q.toPath, Set.mem_univ _⟩
  obtain ⟨p, hp⟩ := (Set.toFinite _).exists_minimalFor
    (fun p : G.Path u v => p.val.weight w) _ hs
  refine ⟨p.val, le_antisymm (le_iInf fun r => ENNReal.coe_le_coe.mpr ?_) ?_⟩
  · exact (hp.le (Set.mem_univ r.toPath)).trans
      ((r.edges_bypass_sublist_edges.map w).sum_le_sum fun _ _ => zero_le)
  · exact weightedDist_le_walk w p.val

/-- Weighted distance satisfies the triangle inequality, including for unreachable pairs. -/
theorem weightedDist_triangle {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0) (u x v : V) :
    G.weightedDist w u v ≤ G.weightedDist w u x + G.weightedDist w x v := by
  change G.weightedDist w u v ≤
    (⨅ p : G.Walk u x, (p.weight w : ℝ≥0∞)) + ⨅ q : G.Walk x v, (q.weight w : ℝ≥0∞)
  refine ENNReal.le_iInf_add_iInf fun p q => ?_
  simpa only [Walk.weight_append, ENNReal.coe_add] using weightedDist_le_walk w (p.append q)

/-- The weighted distance after deletion is the infimum over original walks avoiding the deleted
edges. -/
theorem weightedDist_deleteEdges_eq_iInf {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0)
    (D : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges D).weightedDist w u v =
      ⨅ (p : G.Walk u v) (_ : ∀ e ∈ p.edges, e ∉ D), (p.weight w : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun hp => ?_
    simpa only [Walk.weight, Walk.edges_transfer] using
      weightedDist_le_walk w (p.toDeleteEdges D hp)
  · change _ ≤ ⨅ q : (G.deleteEdges D).Walk u v, (q.weight w : ℝ≥0∞)
    refine le_iInf fun q => ?_
    have hq : ∀ e ∈ (q.mapLe (G.deleteEdges_le D)).edges, e ∉ D := by
      intro e he
      rw [Walk.edges_mapLe_eq_edges] at he
      have he' := q.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges] at he'
      exact he'.2
    refine iInf_le_of_le (q.mapLe (G.deleteEdges_le D)) (iInf_le_of_le hq ?_)
    simp only [Walk.weight, Walk.edges_mapLe_eq_edges, le_refl]

/-- Weighted distance after deletion is infinite exactly when no original walk avoids the deleted
edges. -/
theorem weightedDist_deleteEdges_eq_top_iff {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ≥0)
    (D : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges D).weightedDist w u v = ⊤ ↔
      ¬∃ p : G.Walk u v, ∀ e ∈ p.edges, e ∉ D := by
  rw [weightedDist_deleteEdges_eq_iInf]
  simp [iInf_eq_top, not_exists]

end SimpleGraph
