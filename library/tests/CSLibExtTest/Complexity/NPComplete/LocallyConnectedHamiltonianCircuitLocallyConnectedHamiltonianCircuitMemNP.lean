/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuitLocallyConnectedHamiltonianCircuitMemNP

/-!
# Tests for locally connected Hamiltonian circuit membership in NP
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (Graph HamiltonianCycleUndirectedInstance HamiltonianCycleUndirectedFeasible)
open SimpleGraph

private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

private theorem triangle_accepted : locallyConnectedHamiltonianCircuitDec (bitEncode triangle) =
    true := by
  have adj : ∀ a b : Fin 3, (Graph triangle).Adj a b ↔ a ≠ b := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    decide
  have wf : WellFormed triangle := by
    classical
    refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, fun v => ?_, fun v => ?_⟩
    · have h := (Graph triangle).degree_lt_card_verts v
      simp only [Fintype.card_fin] at h
      omega
    · have : Nonempty ((Graph triangle).neighborSet v) :=
        ⟨⟨v + 1, (adj _ _).2 (by fin_cases v <;> decide)⟩⟩
      refine ⟨fun a b => ?_⟩
      by_cases h : a = b
      · rw [h]
      · exact Adj.reachable ((adj _ _).2 (fun e => h (Subtype.ext e)))
  have feasible : HamiltonianCycleUndirectedFeasible triangle := by
    refine ⟨le_rfl, fun _ => ⟨0, .cons ((adj 0 1).2 (by decide))
      (.cons ((adj 1 2).2 (by decide)) (.cons ((adj 2 0).2 (by decide)) .nil)), ?_⟩⟩
    apply Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.2
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, wf, feasible]

-- The square itself has a circuit, but the two neighbors of vertex 0 have no edge between them.
private abbrev square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private theorem square_rejected : locallyConnectedHamiltonianCircuitDec (bitEncode square) =
    false := by
  have hw : ¬ WellFormed square := by
    intro h
    have firstEdge : (Graph square).Adj 0 1 := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    have lastEdge : (Graph square).Adj 0 3 := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    let a : (Graph square).neighborSet 0 := ⟨1, firstEdge⟩
    let b : (Graph square).neighborSet 0 := ⟨3, lastEdge⟩
    have : Nontrivial ((Graph square).neighborSet 0) := ⟨a, b, fun he => by
      have hval : (1 : Fin 4) = 3 := congrArg Subtype.val he
      exact (by decide : (1 : Fin 4) ≠ 3) hval⟩
    obtain ⟨v, hv⟩ := (h.2.2 0).preconnected.exists_adj_of_nontrivial a
    have impossible : ∀ v : Fin 4, (Graph square).Adj 0 v → ¬ (Graph square).Adj 1 v := by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
      decide
    exact impossible v.val v.property (induce_adj.1 hv)
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hw]

-- A complete graph on nine vertices has degree eight.
private abbrev clique : HamiltonianCycleUndirectedInstance :=
  (9, (List.range 9).flatMap fun a => ((List.range 9).filter (a < ·)).map (a, ·))

private theorem clique_rejected : locallyConnectedHamiltonianCircuitDec (bitEncode clique) =
    false := by
  classical
  have hn : (Graph clique).neighborFinset 0 = Finset.univ.erase 0 := by
    ext v
    rw [mem_neighborFinset (Graph clique) 0 v]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Graph,
      Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    revert v
    decide
  have hd : (Graph clique).degree 0 = 8 := by
    rw [← card_neighborFinset_eq_degree, hn, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hw : ¬ WellFormed clique := fun h => by have := h.2.1 0; omega
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hw]

private abbrev doubled : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 0), (1, 2), (2, 0)])

private theorem doubled_rejected : locallyConnectedHamiltonianCircuitDec (bitEncode doubled) =
    false := by
  have hw : ¬ WellFormed doubled :=
    fun h => (by unfold HamiltonianCycleUndirected.WellFormed; decide :
      ¬ HamiltonianCycleUndirected.WellFormed doubled) h.1
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hw]

-- This graph has connected neighborhoods, but a circuit requires three vertices.
private abbrev singleEdge : HamiltonianCycleUndirectedInstance := (2, [(0, 1)])

private theorem singleEdge_rejected :
    locallyConnectedHamiltonianCircuitDec (bitEncode singleEdge) = false := by
  have hf : ¬ HamiltonianCycleUndirectedFeasible singleEdge := fun h => (by decide : ¬ 3 ≤ 2) h.1
  simp [locallyConnectedHamiltonianCircuitDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode triangle).length ∧ R (bitEncode triangle, w)) ∧
      ∀ x ∈ [bitEncode square, bitEncode clique, bitEncode doubled, bitEncode singleEdge, [true]],
        ∀ w, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, hR⟩ := locallyConnectedHamiltonianCircuit_mem_NP
  have malformed : locallyConnectedHamiltonianCircuitDec [true] = false := by
    have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
    simp [locallyConnectedHamiltonianCircuitDec, h]
  refine ⟨p, R, hp, (hR _).1 triangle_accepted, ?_⟩
  intro x hx w hw
  have rejected : locallyConnectedHamiltonianCircuitDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact square_rejected
    · exact clique_rejected
    · exact doubled_rejected
    · exact singleEdge_rejected
    · exact malformed
  apply Bool.eq_false_iff.mpr
  exact fun hr => by simpa [rejected] using (hR x).2 ⟨w, hw, hr⟩
