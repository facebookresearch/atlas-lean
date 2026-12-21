/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThresholdNumberDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ThresholdNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, bound `1`. -/
private abbrev edge : ThresholdNumberInstance := (2, [(0, 1)], 1)

/-- Two disjoint edges `0 - 1` and `2 - 3`, bound `1`. -/
private abbrev twoK2 : ThresholdNumberInstance := (4, [(0, 1), (2, 3)], 1)

example (i : ThresholdNumberInstance) :
    thresholdNumberDec (bitEncode i) = true ↔ WellFormed i ∧ ThresholdNumberFeasible i := by
  simp [thresholdNumberDec, bitDecode_bitEncode]

/-- Every set of vertices of the edge `0 - 1` is a clique, so zero weights and bound `0` make it
a threshold graph. -/
private theorem edge_threshold (G : SimpleGraph (Fin 2))
    (h : G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩) : IsThresholdGraph G := by
  refine ⟨fun _ => 0, 0, fun S => ⟨fun _ => by simp, fun _ x _ y _ hxy => ?_⟩⟩
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | exact h | exact h.symm

/-- Two disjoint edges `0 - 1` and `2 - 3` (the graph `2K₂`) form no threshold graph: the
cliques `{0, 1}`, `{2, 3}` and the non-cliques `{0, 2}`, `{1, 3}` give contradictory weight
inequalities. -/
private theorem twoK2_not_threshold (H : SimpleGraph (Fin 4))
    (h01 : H.Adj ⟨0, by decide⟩ ⟨1, by decide⟩) (h23 : H.Adj ⟨2, by decide⟩ ⟨3, by decide⟩)
    (n02 : ¬ H.Adj ⟨0, by decide⟩ ⟨2, by decide⟩) (n13 : ¬ H.Adj ⟨1, by decide⟩ ⟨3, by decide⟩) :
    ¬ IsThresholdGraph H := by
  rintro ⟨a, b, h⟩
  have c01 := (h {⟨0, by decide⟩, ⟨1, by decide⟩}).mp (by
    rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => h01)
  have c23 := (h {⟨2, by decide⟩, ⟨3, by decide⟩}).mp (by
    rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => h23)
  have c02 := (h {⟨0, by decide⟩, ⟨2, by decide⟩}).not.mp (by
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]; exact fun hc => n02 (hc (show (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ by decide)))
  have c13 := (h {⟨1, by decide⟩, ⟨3, by decide⟩}).not.mp (by
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]; exact fun hc => n13 (hc (show (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ by decide)))
  rw [Finset.sum_pair (by decide)] at c01 c23 c02 c13
  linarith

/-- The edge is itself a threshold graph. -/
private theorem edge_feasible : ThresholdNumberFeasible edge :=
  ⟨1, le_rfl, fun _ => Graph edge, fun _ => le_rfl, fun _ _ h => ⟨0, h⟩,
    fun _ => edge_threshold _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])⟩

/-- A single spanning subgraph covering both edges of `2K₂` is `2K₂` itself, which is not a
threshold graph; zero subgraphs cover nothing. -/
private theorem twoK2_infeasible : ¬ ThresholdNumberFeasible twoK2 := by
  rintro ⟨k, hk, H, hle, hcov, hth⟩
  have a01 : (Graph twoK2).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have a23 : (Graph twoK2).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  obtain ⟨j, hj⟩ := hcov _ _ a01
  obtain ⟨j', hj'⟩ := hcov _ _ a23
  have : j = j' := Fin.ext (by have := j.isLt; have := j'.isLt; change k ≤ 1 at hk; omega)
  subst this
  refine twoK2_not_threshold (H j) hj hj' (fun h => ?_) (fun h => ?_) (hth j)
  · have := hle j h; simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  · have := hle j h; simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- The decision problem accepts the encoding of `edge`. -/
example : thresholdNumberDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [thresholdNumberDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `twoK2`. -/
example : WellFormed twoK2 ∧ thresholdNumberDec (bitEncode twoK2) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [thresholdNumberDec, bitDecode_bitEncode, twoK2_infeasible]

/-- Malformed: the bound `0`, or a bound above the number of edges. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : ThresholdNumberInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 2) : ThresholdNumberInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : thresholdNumberDec [true] = false := by
  have h : bitDecode (α := ThresholdNumberInstance) [true] = none := rfl
  simp [thresholdNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThresholdNumber
