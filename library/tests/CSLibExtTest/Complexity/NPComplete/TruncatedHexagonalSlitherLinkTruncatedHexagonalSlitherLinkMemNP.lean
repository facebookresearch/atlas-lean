/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
  CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLinkTruncatedHexagonalSlitherLinkMemNP
import Mathlib.Tactic.IntervalCases

/-!
# Tests for truncated hexagonal Slither Link

These tests cover an accepted single dodecagon and rejection of an impossible clue, a clue on
a nonexistent triangle, and a truncated encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open BitstringEncoding

private theorem accepts (i : TruncatedHexagonalSlitherLinkInstance) :
    truncatedHexagonalSlitherLinkDec (bitEncode i) = true ↔
      WellFormed i ∧ TruncatedHexagonalSlitherLinkFeasible i := by
  simp [truncatedHexagonalSlitherLinkDec, bitDecode_bitEncode]

private abbrev zeros : List (List ℕ) := [[0, 0, 0, 0], [0, 0, 0, 0]]

private abbrev oneCell : TruncatedHexagonalSlitherLinkInstance := ([[13]], zeros)

private abbrev p₀ : ℕ × ℕ := (0, 0)
private abbrev p₁ : ℕ × ℕ := (1, 0)
private abbrev p₂ : ℕ × ℕ := (2, 0)
private abbrev p₃ : ℕ × ℕ := (2, 1)
private abbrev p₄ : ℕ × ℕ := (1, 1)
private abbrev p₅ : ℕ × ℕ := (0, 1)

private abbrev boundary : (Graph oneCell).Walk (p₀, p₅) (p₀, p₅) :=
  .cons (v := (p₀, p₁)) (by unfold Graph; decide) <|
  .cons (v := (p₁, p₀)) (by unfold Graph; decide) <|
  .cons (v := (p₁, p₂)) (by unfold Graph; decide) <|
  .cons (v := (p₂, p₁)) (by unfold Graph; decide) <|
  .cons (v := (p₂, p₃)) (by unfold Graph; decide) <|
  .cons (v := (p₃, p₂)) (by unfold Graph; decide) <|
  .cons (v := (p₃, p₄)) (by unfold Graph; decide) <|
  .cons (v := (p₄, p₃)) (by unfold Graph; decide) <|
  .cons (v := (p₄, p₅)) (by unfold Graph; decide) <|
  .cons (v := (p₅, p₄)) (by unfold Graph; decide) <|
  .cons (v := (p₅, p₀)) (by unfold Graph; decide) <|
  .cons (by unfold Graph; decide) .nil

example : truncatedHexagonalSlitherLinkDec (bitEncode oneCell) = true := by
  refine (accepts _).mpr ⟨?_, (p₀, p₅), boundary, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_, by decide, ?_, ?_⟩
    · intro row h
      simp at h
      subst row
      decide
    · intro row h
      simp [zeros] at h
      subst row
      decide
    · intro y hy x hx hc
      have hy' : y ≤ 1 := hy
      have hx' : x ≤ 3 := hx
      interval_cases y <;> interval_cases x <;> exact (Nat.lt_irrefl 0 hc).elim
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    decide
  · intro r hr c hc _
    have hr' : r < 1 := hr
    have hc' : c < 1 := hc
    interval_cases r
    interval_cases c
    decide
  · intro y hy x hx hc
    have hy' : y ≤ 1 := hy
    have hx' : x ≤ 3 := hx
    interval_cases y <;> interval_cases x <;> exact (Nat.lt_irrefl 0 hc).elim

example : truncatedHexagonalSlitherLinkDec
    (bitEncode (([[14]], zeros) : TruncatedHexagonalSlitherLinkInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  rintro ⟨_, u, p, _, hd, _⟩
  have he := hd 0 (by decide) 0 (by decide) (by decide)
  have hb := List.countP_le_length (l := dodecagonSides 0 0)
    (p := fun e => decide (e ∈ p.edges))
  change (dodecagonSides 0 0).countP (· ∈ p.edges) + 1 = 14 at he
  change (dodecagonSides 0 0).countP (· ∈ p.edges) ≤ 12 at hb
  omega

example : truncatedHexagonalSlitherLinkDec
    (bitEncode (([[13]], [[1, 0, 0, 0], [0, 0, 0, 0]]) :
      TruncatedHexagonalSlitherLinkInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts]
  intro h
  have he := h.1.2.2.2.2.2 0 (by decide) 0 (by decide) (by decide)
    s(((0, 0), (0, 0)), ((0, 0), (1, 0))) (by decide)
  rw [SimpleGraph.mem_edgeSet] at he
  exact (by unfold Graph; decide : ¬(Graph ([[13]], [[1, 0, 0, 0], [0, 0, 0, 0]])).Adj
    ((0, 0), (0, 0)) ((0, 0), (1, 0))) he

example : truncatedHexagonalSlitherLinkDec [true] = false := by
  have h : bitDecode (α := TruncatedHexagonalSlitherLinkInstance) [true] = none := rfl
  simp [truncatedHexagonalSlitherLinkDec, h]

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
