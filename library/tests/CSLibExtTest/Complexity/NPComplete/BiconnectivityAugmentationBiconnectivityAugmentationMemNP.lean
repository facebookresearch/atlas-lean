/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BiconnectivityAugmentationBiconnectivityAugmentationMemNP
import Mathlib.Tactic.IntervalCases

/-!
# Tests for biconnectivity augmentation in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)

private def triangleWeights : List (List ℕ) := [[0, 1, 2], [1, 0, 1], [2, 1, 0]]

private def pathInstance (budget : ℕ) : BiconnectivityAugmentationInstance :=
  (3, [(0, 1), (1, 2)], triangleWeights, budget)

private theorem path_well_formed : WellFormed (pathInstance 2) := by
  simp only [WellFormed, pathInstance, triangleWeights, List.length_cons, List.length_nil,
    List.forall_mem_cons]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro u hu v hv
    interval_cases u <;> interval_cases v <;> decide
  · intro u hu v hv hn
    interval_cases u <;> interval_cases v <;> first | contradiction | decide

private theorem path_feasible : BiconnectivityAugmentationFeasible (pathInstance 2) := by
  refine ⟨[(0, 2)], by decide, by decide, ?_⟩
  have htop : edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
    ext u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    revert u v
    decide
  change (edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).IsVertexConnected 2
  rw [htop]
  apply SimpleGraph.isVertexConnected_two_iff.mpr
  refine ⟨by simp, ?_, ?_⟩
  · exact SimpleGraph.connected_top
  · intro v
    have : Nonempty {x : Fin 3 // x ∈ (↑({v} : Finset (Fin 3)) : Set (Fin 3))ᶜ} := by
      fin_cases v
      · exact ⟨⟨1, by decide⟩⟩
      · exact ⟨⟨2, by decide⟩⟩
      · exact ⟨⟨0, by decide⟩⟩
    rw [SimpleGraph.induce_top]
    exact SimpleGraph.connected_top

private theorem path_infeasible_at_one :
    ¬BiconnectivityAugmentationFeasible (pathInstance 1) := by
  rintro ⟨es, -, hcost, hconn⟩
  let costs := es.map (fun e => weight triangleWeights e.1 e.2)
  have hsum : costs.sum ≤ 1 := hcost
  have member_le_sum (l : List ℕ) (h : 2 ∈ l) : 2 ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons k l ih =>
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact (ih h).trans (Nat.le_add_left _ _)
  have htwo : (2 : ℕ) ∉ costs := fun hm => (by decide : ¬(2 : ℕ) ≤ 1)
    ((member_le_sum costs hm).trans hsum)
  have h02 : (0, 2) ∉ es := fun hm => htwo (List.mem_map.mpr ⟨(0, 2), hm, rfl⟩)
  have h20 : (2, 0) ∉ es := fun hm => htwo (List.mem_map.mpr ⟨(2, 0), hm, rfl⟩)
  let S := (↑({1} : Finset (Fin 3)) : Set (Fin 3))ᶜ
  let G := edgeGraph 3 ([(0, 1), (1, 2)] ++ es)
  have hsurvivor (v : S) : v.val = 0 ∨ v.val = 2 := by
    obtain ⟨v, hv⟩ := v
    fin_cases v
    · exact Or.inl rfl
    · exact False.elim (hv (by simp))
    · exact Or.inr rfl
  have hempty : G.induce S = ⊥ := by
    ext u v
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    rcases hsurvivor u with hu | hu <;> rcases hsurvivor v with hv | hv <;>
      rw [hu, hv] <;> simp [G, edgeGraph, SimpleGraph.fromRel_adj, h02, h20]
  change G.IsVertexConnected 2 at hconn
  have hconnected : (G.induce S).Connected := hconn.connected_compl_singleton (by decide) 1
  let u : S := ⟨0, by decide⟩
  let v : S := ⟨2, by decide⟩
  have h := hconnected.preconnected u v
  rw [hempty, SimpleGraph.reachable_bot] at h
  exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val h)

-- A two-edge path can be augmented to a triangle at the exact budget.
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∃ w, w.length ≤ p.eval (bitEncode (pathInstance 2)).length ∧
        R (bitEncode (pathInstance 2), w) = true := by
  obtain ⟨p, R, hR, spec⟩ := biconnectivityAugmentation_mem_NP
  refine ⟨p, R, hR, (spec _).mp ?_⟩
  simp [biconnectivityAugmentationDec, bitDecode_bitEncode, path_well_formed, path_feasible]

-- The same verifier must reject an undecodable bit string and a malformed instance.
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∀ w, (w.length ≤ p.eval 0 → R ([], w) = false) ∧
        (w.length ≤ p.eval (bitEncode (pathInstance 0)).length →
          R (bitEncode (pathInstance 0), w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := biconnectivityAugmentation_mem_NP
  refine ⟨p, R, hR, fun w => ⟨?_, ?_⟩⟩
  · intro hw
    apply Bool.eq_false_iff.mpr
    intro hr
    have h := (spec []).mpr ⟨w, hw, hr⟩
    change false = true at h
    contradiction
  · intro hw
    apply Bool.eq_false_iff.mpr
    intro hr
    have h := (spec _).mpr ⟨w, hw, hr⟩
    have hbad : ¬WellFormed (pathInstance 0) := fun h => Nat.lt_irrefl 0 h.2.2.2.2.2.2.2
    simp [biconnectivityAugmentationDec, bitDecode_bitEncode, hbad] at h

-- Removing the middle vertex disconnects the path unless the cost-two edge is added.
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∀ w, w.length ≤ p.eval (bitEncode (pathInstance 1)).length →
        R (bitEncode (pathInstance 1), w) = false := by
  obtain ⟨p, R, hR, spec⟩ := biconnectivityAugmentation_mem_NP
  refine ⟨p, R, hR, fun w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  have h := (spec _).mpr ⟨w, hw, hr⟩
  simp [biconnectivityAugmentationDec, bitDecode_bitEncode, path_infeasible_at_one] at h

end MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation
