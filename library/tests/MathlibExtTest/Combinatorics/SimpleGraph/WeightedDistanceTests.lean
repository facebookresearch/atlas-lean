/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

meta import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance

/-! Client checks for weighted walks, reachability, and edge deletion. -/

set_option linter.privateModule false

open SimpleGraph
open scoped NNReal ENNReal

namespace WeightedDistanceTests

private abbrev triangle : SimpleGraph (Fin 3) := ⊤
private def cut : Set (Sym2 (Fin 3)) := {s(0, 2)}
private abbrev path : SimpleGraph (Fin 3) := triangle.deleteEdges cut

private def weights (e : Sym2 (Fin 3)) : ℝ≥0 := if e = s(0, 1) then 2 else 3

private theorem adj01 : path.Adj 0 1 := by
  simp [cut]

private theorem adj12 : path.Adj 1 2 := by
  simp [cut]

private def first : path.Walk 0 1 := adj01.toWalk
private def last : path.Walk 1 2 := adj12.toWalk
private def detour : path.Walk 0 2 := first.append last

example : (Walk.nil : path.Walk 0 0).weight weights = 0 := rfl

private theorem first_weight : first.weight weights = 2 := by
  rw [first, Adj.toWalk, Walk.weight_cons, Walk.weight_nil, add_zero]
  simp [weights]

private theorem last_weight : last.weight weights = 3 := by
  rw [last, Adj.toWalk, Walk.weight_cons, Walk.weight_nil, add_zero]
  simp [weights]

private theorem detour_weight : detour.weight weights = 5 := by
  rw [detour, Walk.weight_append, first_weight, last_weight]
  norm_num

example : detour.reverse.weight weights = 5 :=
  (detour.weight_reverse weights).trans detour_weight

example : (first.concat adj12).weight weights = 5 := by
  rw [Walk.weight_concat, first_weight]
  norm_num [weights, Sym2.eq_iff]

-- Traversing one edge twice counts it twice.
example : (first.append first.reverse).weight weights = 4 := by
  rw [Walk.weight_append, Walk.weight_reverse, first_weight]
  norm_num

private def potential (i : Fin 3) : ℝ≥0 := if i = 0 then 5 else if i = 1 then 3 else 0

private theorem potential_le_weight_add {u v : Fin 3} (p : path.Walk u v) :
    potential u ≤ p.weight weights + potential v := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : potential a ≤ weights s(a, b) + potential b := by
      fin_cases a <;> fin_cases b <;> simp_all [cut, potential, weights] <;> norm_num
    rw [Walk.weight_cons, add_assoc]
    exact hstep.trans (add_le_add_right ih _)

private theorem path_distance : path.weightedDist weights 0 2 = 5 := by
  apply le_antisymm
  · simpa [detour_weight] using weightedDist_le_walk weights detour
  · change 5 ≤ ⨅ p : path.Walk 0 2, (p.weight weights : ℝ≥0∞)
    refine le_iInf fun p => ?_
    have h : 5 ≤ p.weight weights := by
      simpa [potential] using potential_le_weight_add p
    exact_mod_cast h

example : ∃ p : path.Walk 0 2, (p.weight weights : ℝ≥0∞) = 5 := by
  rw [← path_distance]
  exact (show path.Reachable 0 2 from ⟨detour⟩).exists_walk_weight_eq_weightedDist weights

example : path.weightedDist weights 0 2 ≤
    path.weightedDist weights 0 1 + path.weightedDist weights 1 2 :=
  weightedDist_triangle path weights 0 1 2

-- Reversing the walks gives the same distance in the other direction.
example : path.weightedDist weights 2 0 = 5 := by
  rw [weightedDist_comm, path_distance]

example : path.weightedDist weights 1 1 = 0 :=
  weightedDist_self path weights 1

private theorem disconnected_distance :
    (⊥ : SimpleGraph (Fin 2)).weightedDist (fun _ => 1) 0 1 = ⊤ := by
  apply (weightedDist_eq_top_iff _).2
  simp

-- Symmetry and the zero diagonal need no reachability between distinct vertices.
example : (⊥ : SimpleGraph (Fin 2)).weightedDist (fun _ => 1) 1 0 = ⊤ := by
  rw [weightedDist_comm, disconnected_distance]

example : (⊥ : SimpleGraph (Fin 2)).weightedDist (fun _ => 1) 0 0 = 0 := by
  simp

-- Without reachability no walk can attain the distance, even on this finite graph.
example : ¬ ∃ p : (⊥ : SimpleGraph (Fin 2)).Walk 0 1,
    (p.weight (fun _ => 1) : ℝ≥0∞) = (⊥ : SimpleGraph (Fin 2)).weightedDist (fun _ => 1) 0 1 := by
  intro ⟨p, hp⟩
  exact ENNReal.coe_ne_top (hp.trans disconnected_distance)

-- Deleting the direct edge leaves a finite distance of 5, strictly above the old distance.
example : triangle.weightedDist weights 0 2 <
    (triangle.deleteEdges cut).weightedDist weights 0 2 := by
  change triangle.weightedDist weights 0 2 < path.weightedDist weights 0 2
  rw [path_distance]
  let direct : triangle.Walk 0 2 := (show triangle.Adj 0 2 by decide).toWalk
  have h : triangle.weightedDist weights 0 2 ≤ 3 := by
    simpa [direct, Adj.toWalk, weights, Sym2.eq_iff] using weightedDist_le_walk weights direct
  exact h.trans_lt (by norm_num)

-- Use the ordinary-import avoidance interface to recover the same finite answer.
example : (⨅ (p : triangle.Walk 0 2) (_ : ∀ e ∈ p.edges, e ∉ cut),
      (p.weight weights : ℝ≥0∞)) = 5 :=
  (weightedDist_deleteEdges_eq_iInf triangle weights cut 0 2).symm.trans path_distance

-- Reachable distinct vertices can have distance zero. Deletion does not break this detour.
example : (triangle.deleteEdges cut).weightedDist (fun _ => 0) 0 2 = 0 := by
  apply le_antisymm _ bot_le
  simpa [detour, first, last, Adj.toWalk] using weightedDist_le_walk (fun _ => 0) detour

-- Deleting the direct edge does not make this pair unreachable.
example : ¬ (triangle.deleteEdges cut).weightedDist weights 0 2 = ⊤ := by
  rw [weightedDist_deleteEdges_eq_top_iff]
  intro h
  refine h ⟨detour.mapLe (triangle.deleteEdges_le cut), ?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  change ∀ e ∈ [s(0, 1), s(1, 2)], e ∉ cut
  simp [cut]

end WeightedDistanceTests
