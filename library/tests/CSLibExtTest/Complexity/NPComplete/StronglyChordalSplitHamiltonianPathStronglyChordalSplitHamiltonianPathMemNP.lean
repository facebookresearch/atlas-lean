/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathStronglyChordalSplitHamiltonianPathMemNP

/-! # Tests for the strongly chordal split Hamiltonian path language -/

namespace CSLibExtTest.Complexity.NPComplete
namespace StronglyChordalSplitHamiltonianPathStronglyChordalSplitHamiltonianPathMemNP

open MetaMathlibExt.BitstringEncoding SimpleGraph
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
open MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath

private abbrev triangle : HamiltonianPathUndirectedInstance := (3, [(0, 1), (1, 2), (0, 2)])

private theorem triangle_adj (u v : Fin 3) : (Graph triangle).Adj u v ↔ u ≠ v := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ triangle.2 ∨ (v.val, u.val) ∈ triangle.2)) ↔ _
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_yes :
    stronglyChordalSplitHamiltonianPathDec (bitEncode triangle) = true := by
  classical
  simp only [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold HamiltonianPathUndirected.WellFormed
    decide
  · refine ⟨({0, 1} : Finset (Fin 3)), ?_, ?_⟩
    · intro u _ v _ huv
      exact (triangle_adj u v).mpr huv
    · intro u hu v hv hne
      have hcomp : ∀ x : Fin 3, x ∈ ({0, 1} : Finset (Fin 3))ᶜ → x = 2 := by decide
      exact (hne ((hcomp u hu).trans (hcomp v hv).symm)).elim
  · constructor
    · intro k hk
      rintro ⟨f⟩
      have hcard := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      have : k ≤ 3 := hcard
      omega
    · intro v c hc _ hlen
      have hb := hc.isPath_tail.support_nodup.length_le_card
      rw [Walk.length_support, Walk.length_tail, Fintype.card_fin] at hb
      have : c.length - 1 + 1 ≤ 3 := hb
      omega
  · refine ⟨[0, 1, 2], by decide, rfl, ?_, ?_⟩
    · intro u
      fin_cases u <;> decide
    · intro j hj
      have h : j = 0 ∨ j = 1 := by simp at hj; omega
      apply (triangle_adj _ _).mpr
      rcases h with rfl | rfl
      · exact (by decide : (0 : Fin 3) ≠ 1)
      · exact (by decide : (1 : Fin 3) ≠ 2)

private def reversedEdge : HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2), (0, 2), (1, 0)])

private theorem reversedEdge_no :
    stronglyChordalSplitHamiltonianPathDec (bitEncode reversedEdge) = false := by
  classical
  simp only [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨_, _, h⟩, _, _⟩, _⟩
  exact (h (0, 1) (by decide)).2.2.2 (by decide)

-- The 3-sun contains a Hamiltonian cycle whose only chords have even distance.
private abbrev sun : HamiltonianPathUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 2), (2, 4), (0, 4)])

private instance instSunAdj (u v : Fin 6) : Decidable ((Graph sun).Adj u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ sun.2 ∨ (v.val, u.val) ∈ sun.2)))

private def sunCycle : (Graph sun).Walk 0 0 :=
  .cons (v := 1) (by decide) <| .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <| .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <| .cons (by decide) .nil

private theorem sun_no :
    stronglyChordalSplitHamiltonianPathDec (bitEncode sun) = false := by
  have hc : sunCycle.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    change ([1, 2, 3, 4, 5, 0] : List (Fin 6)).Nodup ∧ 3 ≤ 6
    decide
  have hno : ¬ HasOddChord sunCycle := by
    rintro ⟨a, b, _, hb, _, hd, hlen, ha⟩
    change b < 6 at hb
    change b - a + 3 ≤ 6 at hlen
    have hab : (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) := by omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (by decide : ¬ (Graph sun).Adj 0 3) ha
    · exact (by decide : ¬ (Graph sun).Adj 1 4) ha
    · exact (by decide : ¬ (Graph sun).Adj 2 5) ha
  have hs : ¬ IsStronglyChordal (Graph sun) :=
    fun h => hno (h.2 _ sunCycle hc ⟨3, rfl⟩ (by decide))
  simp [stronglyChordalSplitHamiltonianPathDec, StronglyChordalSplitHamiltonianPath.WellFormed, hs]

example :
    ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode triangle).length ∧ R (bitEncode triangle, w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode reversedEdge).length →
        R (bitEncode reversedEdge, w) = false) ∧
      ∀ w, w.length ≤ p.eval (bitEncode sun).length → R (bitEncode sun, w) = false := by
  obtain ⟨p, R, hR, hspec⟩ := stronglyChordalSplitHamiltonianPath_mem_NP
  have reject (x : List Bool) (hx : stronglyChordalSplitHamiltonianPathDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    by_contra! h
    have hy := (hspec x).mpr ⟨w, hw, by simpa using h⟩
    simp [hx] at hy
  exact ⟨p, R, hR, (hspec _).mp triangle_yes,
    reject _ reversedEdge_no, reject _ sun_no⟩

end StronglyChordalSplitHamiltonianPathStronglyChordalSplitHamiltonianPathMemNP
end CSLibExtTest.Complexity.NPComplete
