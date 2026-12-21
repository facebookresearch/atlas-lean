/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP
import Mathlib.Tactic.FinCases

/-!
# Fixed connectivity: boundary cases for the NP verifier

When `K = n = 2`, one edge suffices: deleting a single vertex leaves a connected singleton.
The same verifier must reject a repeated undirected edge and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
open MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

private def single : MinimumKConnectedSubgraphFixedKInstance := (2, [(1, 0)], 1)
private def repeated : MinimumKConnectedSubgraphFixedKInstance := (2, [(1, 0), (0, 1)], 1)

private theorem single_yes : minimumKConnectedSubgraphFixedKDec 2 (bitEncode single) = true := by
  classical
  simp only [minimumKConnectedSubgraphFixedKDec, bitDecode_bitEncode, decide_eq_true_eq]
  let G := Cslib.Complexity.Karp.edgeGraph 2 [(1, 0)]
  change WellFormed (2, [(1, 0)], 2, 1) ∧ ∃ H : SimpleGraph (Fin 2), H ≤ G ∧
    H.edgeSet.ncard ≤ 1 ∧ ∀ S : Finset (Fin 2), S.card < 2 → (H.induce (S : Set (Fin 2))ᶜ).Connected
  refine ⟨by simp [WellFormed], G, le_rfl, ?_, ?_⟩
  · have he : G.edgeSet ⊆ {s(0, 1)} := by
      rintro ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [G, Cslib.Complexity.Karp.edgeGraph]
    exact (Set.ncard_le_ncard he).trans_eq (Set.ncard_singleton _)
  · intro S hS
    change S.card < 2 at hS
    have h : ∃ v : Fin 2, v ∉ S := by
      by_contra! h
      have hu := Finset.card_le_card (show Finset.univ ⊆ S from fun v _ => h v)
      simp only [Finset.card_univ, Fintype.card_fin] at hu
      omega
    obtain ⟨w, hw⟩ := h
    have : Nonempty ((S : Set (Fin 2))ᶜ : Set (Fin 2)) := ⟨⟨w, hw⟩⟩
    refine ⟨fun u v => ?_⟩
    by_cases he : u = v
    · rw [he]
    have hn : u.val ≠ v.val := fun h => he (Subtype.ext h)
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    generalize u.val = a, v.val = b at hn ⊢
    fin_cases a <;> fin_cases b <;> simp_all [G, Cslib.Complexity.Karp.edgeGraph]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode single).length ∧ V (bitEncode single, w)) ∧
    ∀ x ∈ [bitEncode repeated, [true]],
      ¬∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) := by
  obtain ⟨p, V, hV, spec⟩ := minimumKConnectedSubgraphFixedK_mem_NP 2 le_rfl
  refine ⟨p, V, hV, (spec _).mp single_yes, fun x hx => ?_⟩
  rw [← spec]
  have bad : bitDecode (α := MinimumKConnectedSubgraphFixedKInstance) [true] = none := rfl
  rcases List.mem_cons.mp hx with rfl | hx
  · simp [minimumKConnectedSubgraphFixedKDec, repeated, WellFormed, withK]
  · rw [List.mem_singleton.mp hx]
    simp [minimumKConnectedSubgraphFixedKDec, bad]

end CSLibExtTest.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKMemNP
