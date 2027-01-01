/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnectedDominatingCyclePlanarBiconnectedMemNP
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Tactic.FinCases

/-!
# Tests for DOMINATING CYCLE on planar 2-connected graphs

The complete graph `K₄` with the bound `3` is a yes-instance: a triangle dominates the fourth vertex
without containing it. Four no-instances each violate one condition: the bound, planarity,
2-connectivity and the simplicity of the edge list. One polynomial-time verifier with polynomially
bounded certificates separates the yes-instance from all of them.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace DominatingCyclePlanarBiconnectedDominatingCyclePlanarBiconnectedMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open DominatingSet (DominatingSetInstance Graph)
open DominatingCyclePlanarBiconnected

/-- The edges of `K₄`. -/
private abbrev edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The graph `K₄`, with room for a triangle. -/
private abbrev four : DominatingSetInstance := (4, edges, 3)

/-- The graph `K₄`, with a bound below the length of every cycle. -/
private abbrev tight : DominatingSetInstance := (4, edges, 2)

/-- The graph `K₄`, with one edge listed in both directions. -/
private abbrev doubled : DominatingSetInstance := (4, (1, 0) :: edges, 3)

/-- The graph `K₅`, which is not planar. -/
private abbrev five : DominatingSetInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 3)

/-- A triangle with a pendant vertex, which is planar but not 2-connected. -/
private abbrev pendant : DominatingSetInstance := (4, [(0, 1), (0, 2), (1, 2), (0, 3)], 3)

private theorem dec_iff (i : DominatingSetInstance) :
    dominatingCyclePlanarBiconnectedDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingCycleFeasible i := by
  simp [dominatingCyclePlanarBiconnectedDec, bitDecode_bitEncode]

/-- A complete graph on more than two vertices is 2-connected. -/
private theorem biconnected_of_complete {n : ℕ} (hn : 2 < n) {G : SimpleGraph (Fin n)}
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v) : G.IsVertexConnected 2 := by
  refine ⟨by simpa using hn, fun S hS => ?_⟩
  obtain ⟨v, hv⟩ : Sᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  have instLocalAuto1 : Nonempty ((S : Set (Fin n))ᶜ : Set (Fin n)) := ⟨⟨v, by simpa using hv⟩⟩
  refine ⟨fun a b => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact SimpleGraph.Reachable.refl _
  · have e : (G.induce (S : Set (Fin n))ᶜ).Adj a b := (hG a b).mpr fun e => hab (Subtype.ext e)
    exact e.reachable

/-- A triangle with a corner joined to all vertices off the triangle is a dominating cycle. -/
private theorem feasible_of_triangle {i : DominatingSetInstance} {a b c : Fin i.1}
    (ab : (Graph i).Adj a b) (bc : (Graph i).Adj b c) (ca : (Graph i).Adj c a) (hK : 3 ≤ i.2.2)
    (dom : ∀ v, v = a ∨ v = b ∨ v = c ∨ (Graph i).Adj a v) : DominatingCycleFeasible i := by
  refine ⟨⟨a, .cons ab (.cons bc (.cons ca .nil)), ?_⟩,
    by simpa [SimpleGraph.Cycle.length] using hK, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    simp [ab.ne, ab.ne', bc.ne, ca.ne, ca.ne']
  · rcases dom v with rfl | rfl | rfl | h
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inr ⟨a, by simp, h⟩

private theorem four_adj (u v : Fin 4) : (Graph four).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem five_adj (u v : Fin 5) : (Graph five).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle `0, 1, 2` of `K₄` dominates the vertex `3`. -/
private theorem four_yes : dominatingCyclePlanarBiconnectedDec (bitEncode four) = true := by
  refine (dec_iff _).mpr ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide,
    CompleteGraphFour.k4Graph_isPlanar, biconnected_of_complete (by decide) four_adj⟩,
    feasible_of_triangle (a := 0) (b := 1) (c := 2) ((four_adj _ _).mpr (by decide))
      ((four_adj _ _).mpr (by decide)) ((four_adj _ _).mpr (by decide)) le_rfl fun v => ?_⟩
  by_cases h : v = 0
  · exact .inl h
  · exact .inr (.inr (.inr ((four_adj 0 v).mpr (Ne.symm h))))

/-- The instance `tight` is well formed, but no cycle has at most two vertices. -/
private theorem tight_no : WellFormed tight ∧
    dominatingCyclePlanarBiconnectedDec (bitEncode tight) = false := by
  refine ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide,
    CompleteGraphFour.k4Graph_isPlanar, biconnected_of_complete (by decide) four_adj⟩,
    Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨-, c, hc, -⟩ := (dec_iff _).mp h
  exact absurd (c.isCycle.three_le_length.trans hc) (by decide)

/-- The graph `K₅` is 2-connected with a dominating triangle, but not planar. -/
private theorem five_no : (Graph five).IsVertexConnected 2 ∧ DominatingCycleFeasible five ∧
    dominatingCyclePlanarBiconnectedDec (bitEncode five) = false := by
  refine ⟨biconnected_of_complete (by decide) five_adj,
    feasible_of_triangle (a := 0) (b := 1) (c := 2) ((five_adj _ _).mpr (by decide))
      ((five_adj _ _).mpr (by decide)) ((five_adj _ _).mpr (by decide)) le_rfl fun v => ?_,
    Bool.eq_false_iff.mpr fun h => ?_⟩
  · by_cases h : v = 0
    · exact .inl h
    · exact .inr (.inr (.inr ((five_adj 0 v).mpr (Ne.symm h))))
  · have planar := ((dec_iff _).mp h).1.2.2.1
    have complete : Graph five = (⊤ : SimpleGraph (Fin 5)) := by
      ext u v
      exact five_adj u v
    rw [complete] at planar
    have bound := (SimpleGraph.IsPlanar.degree_sum_bounds _ planar (by simp)).1
    simp at bound

/-- The triangle of `pendant` dominates the pendant vertex, but its neighbour is a cut vertex. -/
private theorem pendant_no : (Graph pendant).IsPlanar ∧ DominatingCycleFeasible pendant ∧
    dominatingCyclePlanarBiconnectedDec (bitEncode pendant) = false := by
  have adj (u v : Fin 4) : (Graph pendant).Adj u v ↔
      u ≠ v ∧ (u ≠ 3 ∨ v = 0) ∧ (v ≠ 3 ∨ u = 0) := by
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨CompleteGraphFour.isPlanar_of_injective_hom id Function.injective_id
      (fun u v h => (four_adj u v).mpr h.ne) CompleteGraphFour.k4Graph_isPlanar,
    feasible_of_triangle (a := 0) (b := 1) (c := 2) ((adj _ _).mpr (by decide))
      ((adj _ _).mpr (by decide)) ((adj _ _).mpr (by decide)) le_rfl fun v => ?_,
    Bool.eq_false_iff.mpr fun h => ?_⟩
  · by_cases h : v = 0
    · exact .inl h
    · exact .inr (.inr (.inr ((adj 0 v).mpr ⟨Ne.symm h, .inl (by decide), .inr rfl⟩)))
  · have conn := ((dec_iff _).mp h).1.2.2.2.connected_compl_singleton (by decide) 0
    obtain ⟨w⟩ := conn.preconnected ⟨3, by simp⟩ ⟨1, by simp⟩
    cases w with
    | @cons _ v _ e _ =>
      have hv : v.1 ≠ 0 := by simpa using v.2
      have e' : (Graph pendant).Adj 3 v.1 := e
      exact hv (((adj _ _).mp e').2.1.resolve_left (by simp))

/-- An edge listed in both directions is malformed. -/
private theorem doubled_no :
    dominatingCyclePlanarBiconnectedDec (bitEncode doubled) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have hw : DominatingSet.WellFormed doubled := ((dec_iff _).mp h).1.1
  unfold DominatingSet.WellFormed at hw
  revert hw
  decide

/-- One polynomial-time verifier accepts a short certificate for `K₄` and rejects every short
certificate for the four no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode four).length ∧
        R (bitEncode four, w) = true) ∧
      ∀ i ∈ [tight, five, pendant, doubled], ∀ w : List Bool,
        w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false := by
  obtain ⟨p, R, hR, h⟩ := dominatingCyclePlanarBiconnected_mem_NP
  refine ⟨p, R, hR, (h _).mp four_yes, fun i hi w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  have no : dominatingCyclePlanarBiconnectedDec (bitEncode i) = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact tight_no.2
    · exact five_no.2.2
    · exact pendant_no.2.2
    · exact doubled_no
  exact Bool.false_ne_true (no.symm.trans ((h _).mpr ⟨w, hw, hr⟩))

end DominatingCyclePlanarBiconnectedDominatingCyclePlanarBiconnectedMemNP

end CSLibExtTest.Complexity.NPComplete
