/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditaryPathwidthBipartiteDistanceHereditaryMemNP
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.FinCases

/-!
# Certificates for pathwidth on bipartite distance-hereditary graphs

A single polynomial-time verifier characterizes feasibility on every well-formed input,
including those with noncanonical encodings. A square and a hexagon distinguish the
distance condition at the same width bound. Malformed inputs are rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PathwidthBipartiteDistanceHereditaryPathwidthBipartiteDistanceHereditaryMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    ∀ x (i : PathwidthChordalGraphsInstance), bitDecode x = some i → WellFormed i →
      (PathwidthChordalGraphsFeasible i ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w)) := by
  obtain ⟨p, V, hp, h⟩ := pathwidthBipartiteDistanceHereditary_mem_NP
  refine ⟨p, V, hp, fun x i hx hi => ?_⟩
  simpa [pathwidthBipartiteDistanceHereditaryDec, hx, hi] using h x

open SimpleGraph

local instance instDecidableGraphAdj (i : PathwidthChordalGraphsInstance) (u v : Fin i.1) :
    Decidable ((Graph i).Adj u v) := by
  change Decidable (u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1))
  infer_instance

private abbrev square : PathwidthChordalGraphsInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)

-- Opposite corners share every neighbor, including the first step of an induced walk.
private theorem square_distances : IsDistanceHereditary (Graph square) := by
  have share : ∀ a b c : Fin 4, ¬(Graph square).Adj a b →
      (Graph square).Adj a c → (Graph square).Adj b c := by
    intro a
    fin_cases a <;> decide
  intro S h x y
  by_cases eq : x = y
  · simp [eq]
  by_cases adj : (Graph square).Adj x y
  · exact (dist_eq_one_iff_adj.mpr adj : ((Graph square).induce S).dist x y = 1).trans
      (dist_eq_one_iff_adj.mpr adj).symm
  obtain ⟨w⟩ := h.preconnected x y
  cases w with
  | nil => exact (eq rfl).elim
  | @cons _ z y hz _ =>
    have hy := share x y z adj hz
    have inner : ((Graph square).induce S).edist x y = 2 :=
      edist_eq_two_iff.mpr ⟨eq, adj, z, (mem_commonNeighbors _).mpr ⟨hz, hy⟩⟩
    have outer : (Graph square).edist x y = 2 :=
      edist_eq_two_iff.mpr ⟨fun e => eq (Subtype.ext e), adj, z,
        (mem_commonNeighbors _).mpr ⟨hz, hy⟩⟩
    rw [dist, dist, inner, outer]

-- A two-bag decomposition of the square keeps both opposite corners in both bags.
example : pathwidthBipartiteDistanceHereditaryDec (bitEncode square) = true := by
  simp only [pathwidthBipartiteDistanceHereditaryDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, square_distances, by decide⟩, ?_⟩
  · let color : Fin 4 → Fin 2 := fun v => if v = 0 ∨ v = 2 then 0 else 1
    have proper : ∀ u v, (Graph square).Adj u v → color u ≠ color v := by
      unfold color
      decide
    exact ⟨Coloring.mk color fun {u v} => proper u v⟩
  · refine ⟨2, fun t => if t = 0 then {0, 1, 2} else {0, 2, 3}, ?_, by decide⟩
    refine ⟨by decide, ?_, ?_⟩
    · intro u
      fin_cases u <;> decide
    · intro v i j k hij hjk hi hk
      rcases (show j = i ∨ j = k by omega) with rfl | rfl
      · exact hi
      · exact hk

private abbrev hexagon : PathwidthChordalGraphsInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 2)

-- The path from 0 to 4 through 1, 2, 3 omits their only common neighbor, 5.
example : pathwidthBipartiteDistanceHereditaryDec (bitEncode hexagon) = false := by
  simp only [pathwidthBipartiteDistanceHereditaryDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨_, _, hd, _⟩, _⟩
  let w : (Graph hexagon).Walk 0 4 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
      (.cons (v := 3) (by decide) (.cons (by decide) .nil)))
  let S : Set (Fin 6) := {v | v ∈ w.support}
  let u : S := ⟨0, w.start_mem_support⟩
  let v : S := ⟨4, w.end_mem_support⟩
  have conn : ((Graph hexagon).induce S).Connected := w.connected_induce_support
  have shortcut : (Graph hexagon).edist 0 4 = 2 := by
    refine edist_eq_two_iff.mpr ⟨by decide, ?_, 5, (mem_commonNeighbors _).mpr ?_⟩ <;> decide
  have inner : ((Graph hexagon).induce S).edist u v = 2 := by
    rw [← (conn.preconnected u v).coe_dist_eq_edist, hd S conn]
    simp [u, v, dist, shortcut]
  obtain ⟨z, hz⟩ := (edist_eq_two_iff.mp inner).2.2
  have disjoint : ∀ a ∈ w.support, ¬((Graph hexagon).Adj 0 a ∧ (Graph hexagon).Adj 4 a) := by
    change ∀ a ∈ ([0, 1, 2, 3, 4] : List (Fin 6)),
      ¬((Graph hexagon).Adj 0 a ∧ (Graph hexagon).Adj 4 a)
    decide
  exact disjoint z z.property ((mem_commonNeighbors _).mp hz)

-- The second entry repeats the first undirected edge in the opposite orientation.
example : pathwidthBipartiteDistanceHereditaryDec
    (bitEncode ((3, [(0, 1), (1, 0), (1, 2)], 1) : PathwidthChordalGraphsInstance)) = false := by
  simp only [pathwidthBipartiteDistanceHereditaryDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, _⟩
  exact (h.1.2 (0, 1) (by simp)).2.2.2 (by simp)

example : pathwidthBipartiteDistanceHereditaryDec [true] = false := rfl

end PathwidthBipartiteDistanceHereditaryPathwidthBipartiteDistanceHereditaryMemNP
end CSLibExtTest.Complexity.NPComplete
