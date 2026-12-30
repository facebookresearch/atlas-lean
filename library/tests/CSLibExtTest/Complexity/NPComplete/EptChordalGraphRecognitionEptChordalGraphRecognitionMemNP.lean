/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EptChordalGraphRecognitionEptChordalGraphRecognitionMemNP

/-!
# Certificates for chordal EPT graph recognition

The NP verifier has a bounded accepting certificate for the complete graph on four vertices.
Every bounded certificate is rejected for the four-cycle, a repeated edge, and an incomplete
encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.EptChordalGraphRecognition

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EptChordalGraphRecognition
open MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition
open SimpleGraph

private def clique : EptGraphRecognitionInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private def square : EptGraphRecognitionInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private def repeated : EptGraphRecognitionInstance := (4, [(0, 1), (0, 1)])

private theorem completeGraph : Graph clique = ⊤ := by
  ext u v
  change (u ≠ v ∧ (((u.val, v.val) ∈ clique.2) ∨ (v.val, u.val) ∈ clique.2)) ↔ u ≠ v
  revert u v
  decide

private theorem clique_yes : eptChordalGraphRecognitionDec (bitEncode clique) = true := by
  have ready : WellFormed clique := by unfold clique WellFormed; decide
  suffices feasible : EptChordalGraphRecognitionFeasible clique by
    simp [eptChordalGraphRecognitionDec, bitDecode_bitEncode, ready, feasible]
  refine ⟨?_, ?_⟩
  · intro k hk h
    obtain ⟨f⟩ := h
    have hcard := Fintype.card_le_of_injective f f.injective
    change Fintype.card (Fin k) ≤ Fintype.card (Fin 4) at hcard
    simp only [Fintype.card_fin] at hcard
    have heq : k = 4 := by omega
    subst k
    have opposite : ¬ (cycleGraph 4).Adj (0 : Fin 4) 2 := by decide
    apply opposite
    apply f.map_rel_iff.mp
    have allEdges {u v : Fin clique.1} (hne : u ≠ v) : (Graph clique).Adj u v := by
      rwa [completeGraph, top_adj]
    exact allEdges (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
  · have h : (pathGraph 2).Adj (0 : Fin 2) 1 := by
      rw [pathGraph_adj]
      decide
    refine ⟨2, pathGraph 2, fun _ => 0, fun _ => 1, fun _ => h.toWalk,
      isTree_pathGraph_add_one 1, fun _ => h.isPath_toWalk, fun u v huv => ?_⟩
    rw [completeGraph, top_adj]
    exact iff_of_true huv ⟨s(0, 1), by simp, by simp⟩

private theorem square_no : eptChordalGraphRecognitionDec (bitEncode square) = false := by
  have graph_eq : Graph square = cycleGraph 4 := by
    change Cslib.Complexity.Karp.edgeGraph 4 square.2 = cycleGraph 4
    ext u v
    change (u ≠ v ∧ ((u.val, v.val) ∈ square.2 ∨ (v.val, u.val) ∈ square.2)) ↔ _
    rw [cycleGraph_adj]
    revert u v
    decide
  have h : ¬ EptChordalGraphRecognitionFeasible square := by
    intro hf
    have t := hf.1 4 le_rfl
    rw [graph_eq] at t
    exact t ⟨⟨⟨id, fun _ _ h => h⟩, Iff.rfl⟩⟩
  simp [eptChordalGraphRecognitionDec, bitDecode_bitEncode, h]

private theorem repeated_no : eptChordalGraphRecognitionDec (bitEncode repeated) = false := by
  have h : ¬ WellFormed repeated := by unfold repeated WellFormed; decide
  simp [eptChordalGraphRecognitionDec, bitDecode_bitEncode, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode clique).length ∧ R (bitEncode clique, w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode square).length → R (bitEncode square, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode repeated).length → R (bitEncode repeated, w) = false) ∧
    (∀ w, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := eptChordalGraphRecognition_mem_NP
  have accepted := (spec (bitEncode clique)).mp clique_yes
  have reject (x : List Bool) (hx : eptChordalGraphRecognitionDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases h : R (x, w) with
    | false => rfl
    | true =>
      have yes := (spec x).mpr ⟨w, hw, h⟩
      simp [hx] at yes
  have incomplete : eptChordalGraphRecognitionDec [true] = false := rfl
  exact ⟨p, R, hR, accepted, reject _ square_no, reject _ repeated_no, reject _ incomplete⟩

end CSLibExtTest.Complexity.NPComplete.EptChordalGraphRecognition
