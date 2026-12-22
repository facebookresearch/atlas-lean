/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteUniqueNeighbor
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SimpleGraph

private abbrev Vertex := Fin 2 ⊕ Fin 5

private def left : Finset Vertex := Finset.univ.map Function.Embedding.inl

private def right : Finset Vertex := Finset.univ.map Function.Embedding.inr

-- The two left vertices share right vertex 2. The shortened fixture deletes the edge to 4.
private def crossEdge (shortened : Bool) : Vertex → Vertex → Prop
  | .inl l, .inr r => if l = 0 then r ≤ 2 else 2 ≤ r ∧ (shortened = false ∨ r < 4)
  | _, _ => False

private instance (shortened : Bool) : DecidableRel (crossEdge shortened) := fun u v => by
  cases u <;> cases v <;> unfold crossEdge <;> infer_instance

private def testGraph (shortened : Bool) : SimpleGraph Vertex := fromRel (crossEdge shortened)

private instance (shortened : Bool) : DecidableRel (testGraph shortened).Adj :=
  inferInstanceAs (DecidableRel (fromRel (crossEdge shortened)).Adj)

private theorem testGraph_bipartite (shortened : Bool) :
    (testGraph shortened).IsBipartiteWith (left : Set Vertex) (right : Set Vertex) := by
  constructor
  · rw [Set.disjoint_left]
    intro v hvL hvR
    cases v <;> simp [left, right] at hvL hvR
  · intro u v huv
    cases u <;> cases v <;> simp_all [testGraph, crossEdge, left, right]

private def neighbors (shortened : Bool) (S : Finset Vertex) : Finset Vertex :=
  right.filter fun v => 0 < (S.bipartiteBelow (testGraph shortened).Adj v).card

private def uniqueNeighbors (shortened : Bool) (S : Finset Vertex) : Finset Vertex :=
  right.filter fun v => (S.bipartiteBelow (testGraph shortened).Adj v).card = 1

-- Compute both sets, including the shared neighbour, without the theorem.
example : neighbors false left = right := by decide

example : uniqueNeighbors false left = right.erase (.inr 2) := by decide

example : neighbors false ∅ = ∅ ∧ uniqueNeighbors false ∅ = ∅ := by decide

example : 2 * (neighbors false left).card = (uniqueNeighbors false left).card + 3 * left.card := by
  decide

private theorem regular_expansion_nat (S : Finset Vertex) (hS : S ⊆ left) :
    5 * S.card ≤ 2 * (neighbors false S).card := by
  have h : ∀ T ∈ left.powerset, 5 * T.card ≤ 2 * (neighbors false T).card := by decide +kernel
  exact h S (Finset.mem_powerset.mpr hS)

-- The lossless bound at ε = 1/6 is attained at the cutoff γ = 1.
example : (3 : ℝ) * (1 - 2 * (1 / 6)) * left.card = (uniqueNeighbors false left).card := by
  have hL : left.card = 2 := by decide
  have hU : (uniqueNeighbors false left).card = 4 := by decide
  norm_num [hL, hU]

-- The shortened graph is not left-regular, but both bounded-degree inequalities hold.
example : (testGraph true).degree (.inl 0) = 3 ∧ (testGraph true).degree (.inl 1) = 2 := by
  decide

example : 2 * (neighbors true left).card ≤ (uniqueNeighbors true left).card + 3 * left.card := by
  decide

example :
    (2 : ℝ) * left.card ≤ (neighbors true left).card ∧
      (2 * (2 : ℝ) - 3) * left.card ≤ (uniqueNeighbors true left).card := by
  have hL : left.card = 2 := by decide
  have hN : (neighbors true left).card = 4 := by decide
  have hU : (uniqueNeighbors true left).card = 3 := by decide
  norm_num [hL, hN, hU]

-- Use the public theorem with a verified expansion hypothesis for every left subset.
example : (3 : ℝ) * (1 - 2 * (1 / 6)) * left.card ≤ (uniqueNeighbors false left).card := by
  apply ((testGraph false).unique_neighbor_expansion (testGraph_bipartite false) 3).2
    (by decide) 1 (1 / 6) (by norm_num) (by norm_num) _ left Finset.Subset.rfl
    (by rw [one_mul])
  intro S hS _
  change (3 : ℝ) * (1 - 1 / 6) * S.card ≤ (neighbors false S).card
  have h : (5 : ℝ) * S.card ≤ 2 * (neighbors false S).card := by
    exact_mod_cast regular_expansion_nat S hS
  linarith

end SimpleGraph
