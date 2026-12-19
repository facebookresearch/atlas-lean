/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphHomomorphismDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphHomomorphismInstance) :
    graphHomomorphismDec (bitEncode i) = true ↔ WellFormed i ∧ GraphHomomorphismFeasible i := by
  simp [graphHomomorphismDec, bitDecode_bitEncode]

/-- Adjacency in the target graph is membership of either orientation in the target list. -/
private theorem target_adj (i : GraphHomomorphismInstance) (u v : Fin i.2.2.1) :
    (GraphTarget i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.2.2 ∨ ((v : ℕ),
        (u : ℕ)) ∈ i.2.2.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The path `0 - 1 - 2` mapped to the edge `0 1`. -/
private abbrev pathToEdge : GraphHomomorphismInstance := (3, [(0, 1), (1, 2)], 2, [(0, 1)])

/-- Folding the path onto the edge (`0, 2 ↦ 0`, `1 ↦ 1`) is a homomorphism: the decision problem
accepts. -/
example : graphHomomorphismDec (bitEncode pathToEdge) = true := by
  let : DecidableRel (GraphTarget pathToEdge).Adj := fun u v =>
    decidable_of_iff _ (target_adj pathToEdge u v).symm
  have hw : WellFormed pathToEdge := by unfold WellFormed; decide
  have hf : GraphHomomorphismFeasible pathToEdge :=
    ⟨fun v => ⟨v.val % 2, Nat.mod_lt _ two_pos⟩, by decide⟩
  simp [graphHomomorphismDec, bitDecode_bitEncode, hw, hf]

/-- The triangle mapped to the edge `0 1`. -/
private abbrev triangleToEdge : GraphHomomorphismInstance := (3, [(0, 1), (1, 2), (0, 2)], 2, [(0,
    1)])

/-- Two of the triangle's three vertices share an image, and the edge between them has no image:
the decision problem rejects. -/
example : WellFormed triangleToEdge ∧ graphHomomorphismDec (bitEncode triangleToEdge) = false := by
  let : DecidableRel (GraphTarget triangleToEdge).Adj := fun u v =>
    decidable_of_iff _ (target_adj triangleToEdge u v).symm
  have hf : ¬ GraphHomomorphismFeasible triangleToEdge := by
    unfold GraphHomomorphismFeasible
    decide
  exact ⟨by unfold WellFormed; decide, by simp [graphHomomorphismDec, bitDecode_bitEncode, hf]⟩

/-- A source pair with an endpoint out of range imposes no condition, so the instance is feasible
with no target edges, but it is malformed: the decision problem rejects it. -/
example : GraphHomomorphismFeasible ((1, [(0, 5)], 1, []) : GraphHomomorphismInstance) ∧
    graphHomomorphismDec (bitEncode ((1, [(0, 5)], 1,
        []) : GraphHomomorphismInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 5)], 1, []) : GraphHomomorphismInstance) :=
      by unfold WellFormed; decide
  refine ⟨⟨fun v => v, fun e he h1 h2 => ?_⟩, by simp [graphHomomorphismDec, bitDecode_bitEncode,
      hw]⟩
  simp only [List.mem_singleton] at he
  subst he
  exact absurd h2 (by decide)

/-- A repeated target edge is malformed, though the edge still receives the source edge: the
decision problem rejects it. -/
example : GraphHomomorphismFeasible ((2, [(0, 1)], 2, [(0, 1), (0,
    1)]) : GraphHomomorphismInstance) ∧
    graphHomomorphismDec (bitEncode ((2, [(0, 1)], 2, [(0, 1), (0,
        1)]) : GraphHomomorphismInstance)) = false := by
  let : DecidableRel (GraphTarget ((2, [(0, 1)], 2, [(0, 1), (0,
      1)]) : GraphHomomorphismInstance)).Adj := fun u v =>
    decidable_of_iff _ (target_adj _ u v).symm
  have hw : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1), (0, 1)]) : GraphHomomorphismInstance) :=
      by unfold WellFormed; decide
  exact ⟨⟨fun v => v, by decide⟩, by simp [graphHomomorphismDec, bitDecode_bitEncode, hw]⟩

/-- A target pair with an endpoint out of range gives no edge, so nothing can receive the source
edge. -/
example : ¬ GraphHomomorphismFeasible ((2, [(0, 1)], 2, [(0, 7)]) : GraphHomomorphismInstance) := by
  let : DecidableRel (GraphTarget ((2, [(0, 1)], 2, [(0,
      7)]) : GraphHomomorphismInstance)).Adj := fun u v =>
    decidable_of_iff _ (target_adj _ u v).symm
  unfold GraphHomomorphismFeasible
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphHomomorphismDec [true] = false := by
  have h : bitDecode (α := GraphHomomorphismInstance) [true] = none := rfl
  simp [graphHomomorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism
