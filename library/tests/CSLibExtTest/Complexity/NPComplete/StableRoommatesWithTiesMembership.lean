/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StableRoommatesWithTiesMembership
import Mathlib.Tactic.FinCases

/-!
# STABLE ROOMMATES WITH TIES NP membership tests

Concrete instances cover empty and singleton populations, diagonal ranks ignored during blocking
checks, weak stability with ties, the unsolvable 3-agent odd preference cycle, malformed and
undecodable inputs, noncanonical binary payloads, large rank values, and the verifier promised
by `stableRoommatesWithTies_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.StableRoommatesWithTiesMembership

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies

private abbrev twoAgentInstance : StableRoommatesWithTiesInstance :=
  (2, [[0, 5], [0, 5]])

private abbrev tieYesInstance : StableRoommatesWithTiesInstance :=
  (3, [[0, 1, 2], [1, 0, 1], [1, 2, 0]])

private abbrev oddCycleInstance : StableRoommatesWithTiesInstance :=
  (3, [[0, 1, 2], [2, 0, 1], [1, 2, 0]])

private theorem empty_yes :
    stableRoommatesWithTiesDec (bitEncode ((0, []) : StableRoommatesWithTiesInstance)) = true := by
  classical
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨rfl, by simp⟩, Fin.elim0, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩

private theorem singleton_yes :
    stableRoommatesWithTiesDec
      (bitEncode ((1, [[7]]) : StableRoommatesWithTiesInstance)) = true := by
  classical
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨rfl, by simp⟩, id, fun _ => rfl, fun v w h => ?_⟩
  fin_cases v; fin_cases w
  exact h.1 rfl

private theorem twoAgent_yes :
    stableRoommatesWithTiesDec (bitEncode twoAgentInstance) = true := by
  classical
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  let μ : Fin 2 → Fin 2 := fun v => if v = 0 then 1 else 0
  refine ⟨⟨rfl, by simp⟩, μ, fun v => by fin_cases v <;> rfl, fun v w h => ?_⟩
  fin_cases v <;> fin_cases w
  · exact h.1 rfl
  · exact h.2.1 rfl
  · exact h.2.1 rfl
  · exact h.1 rfl

private theorem tie_yes :
    stableRoommatesWithTiesDec (bitEncode tieYesInstance) = true := by
  classical
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  let μ : Fin 3 → Fin 3
    | 0 => 1 | 1 => 0 | 2 => 2
  refine ⟨⟨rfl, by simp⟩, μ, fun v => by fin_cases v <;> rfl, fun v w h => ?_⟩
  obtain ⟨hne, hmu, hv, hw⟩ := h
  fin_cases v <;> fin_cases w
  all_goals first
    | exact hne rfl
    | exact hmu rfl
    | (simp [μ, rank, tieYesInstance] at hv hw)

private theorem oddCycle_no :
    stableRoommatesWithTiesDec (bitEncode oddCycleInstance) = false := by
  classical
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hfeas⟩
  change ∃ μ : Fin 3 → Fin 3, Function.Involutive μ ∧ ∀ v w, ¬ Blocks oddCycleInstance μ v w
    at hfeas
  obtain ⟨μ, hinv, hstab⟩ := hfeas
  have h0_cases : μ 0 = 0 ∨ μ 0 = 1 ∨ μ 0 = 2 := by
    have := (μ 0).isLt; omega
  rcases h0_cases with h0 | h0 | h0
  · have h1_cases : μ 1 = 0 ∨ μ 1 = 1 ∨ μ 1 = 2 := by
      have := (μ 1).isLt; omega
    rcases h1_cases with h1 | h1 | h1
    · have := hinv 1; rw [h1, h0] at this; exact absurd this (by decide)
    · exact hstab 0 1 ⟨by decide, by simp [h0], Or.inl h0, Or.inl h1⟩
    · have h2 : μ 2 = 1 := by have := hinv 1; rw [h1] at this; exact this
      exact hstab 2 0 ⟨by decide, by simp [h2],
        Or.inr (by simp [h2, rank, oddCycleInstance]), Or.inl h0⟩
  · have h1 : μ 1 = 0 := by have := hinv 0; rw [h0] at this; exact this
    have h2 : μ 2 = 2 := by
      have h2_cases : μ 2 = 0 ∨ μ 2 = 1 ∨ μ 2 = 2 := by
        have := (μ 2).isLt; omega
      rcases h2_cases with h2 | h2 | h2
      · have := hinv 2; rw [h2, h0] at this; exact absurd this (by decide)
      · have := hinv 2; rw [h2, h1] at this; exact absurd this (by decide)
      · exact h2
    exact hstab 1 2 ⟨by decide, by simp [h1],
      Or.inr (by simp [h1, rank, oddCycleInstance]), Or.inl h2⟩
  · have h2 : μ 2 = 0 := by have := hinv 0; rw [h0] at this; exact this
    have h1 : μ 1 = 1 := by
      have h1_cases : μ 1 = 0 ∨ μ 1 = 1 ∨ μ 1 = 2 := by
        have := (μ 1).isLt; omega
      rcases h1_cases with h1 | h1 | h1
      · have := hinv 1; rw [h1, h0] at this; exact absurd this (by decide)
      · exact h1
      · have := hinv 1; rw [h1, h2] at this; exact absurd this (by decide)
    exact hstab 0 1 ⟨by decide, by simp [h0],
      Or.inr (by simp [h0, rank, oddCycleInstance]), Or.inl h1⟩

example : stableRoommatesWithTiesDec (bitEncode ((2, [[0, 1]]) :
    StableRoommatesWithTiesInstance)) = false := by
  classical
  simp [stableRoommatesWithTiesDec, WellFormed]

example : stableRoommatesWithTiesDec (bitEncode ((2, [[0, 1], [0]]) :
    StableRoommatesWithTiesInstance)) = false := by
  classical
  simp [stableRoommatesWithTiesDec, WellFormed]

example : stableRoommatesWithTiesDec (bitEncode ((2 ^ 100, []) :
    StableRoommatesWithTiesInstance)) = false := by
  classical
  simp [stableRoommatesWithTiesDec, WellFormed]

example : stableRoommatesWithTiesDec [] = false := by
  have hd : bitDecode (α := StableRoommatesWithTiesInstance) [] = none := rfl
  simp [stableRoommatesWithTiesDec, hd]

example : stableRoommatesWithTiesDec [true] = false := by
  have hd : bitDecode (α := StableRoommatesWithTiesInstance) [true] = none := rfl
  simp [stableRoommatesWithTiesDec, hd]

example : stableRoommatesWithTiesDec
    (delimit [false] ++ bitEncode (([[0, 5], [0, 5]]) : List (List ℕ))) = true := by
  classical
  have hd : bitDecode (α := StableRoommatesWithTiesInstance)
      (delimit [false] ++ bitEncode (([[0, 5], [0, 5]]) : List (List ℕ))) =
      some twoAgentInstance := by decide
  rw [stableRoommatesWithTiesDec, hd]
  simpa [stableRoommatesWithTiesDec] using twoAgent_yes

example : stableRoommatesWithTiesDec
    (delimit (Computability.encodeNat 3) ++
      delimit (delimit [] ++ delimit [true] ++ delimit [false]) ++
      delimit (delimit [false] ++ delimit [] ++ delimit [true]) ++
      delimit (delimit [true] ++ delimit [false] ++ delimit [])) = false := by
  classical
  have hd : bitDecode (α := StableRoommatesWithTiesInstance)
      (delimit (Computability.encodeNat 3) ++
        delimit (delimit [] ++ delimit [true] ++ delimit [false]) ++
        delimit (delimit [false] ++ delimit [] ++ delimit [true]) ++
        delimit (delimit [true] ++ delimit [false] ++ delimit [])) =
      some oddCycleInstance := by decide
  rw [stableRoommatesWithTiesDec, hd]
  simpa [stableRoommatesWithTiesDec] using oddCycle_no

example : stableRoommatesWithTiesDec
    (bitEncode ((2, [[0, 2 ^ 100], [2 ^ 100, 0]]) : StableRoommatesWithTiesInstance)) = true := by
  classical
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  let μ : Fin 2 → Fin 2 := fun v => if v = 0 then 1 else 0
  refine ⟨⟨rfl, by simp⟩, μ, fun v => by fin_cases v <;> rfl, fun v w h => ?_⟩
  fin_cases v <;> fin_cases w
  · exact h.1 rfl
  · exact h.2.1 rfl
  · exact h.2.1 rfl
  · exact h.1 rfl

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode tieYesInstance).length ∧
      R (bitEncode tieYesInstance, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oddCycleInstance).length →
      R (bitEncode oddCycleInstance, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := stableRoommatesWithTies_mem_NP
  refine ⟨p, R, hR, (h _).mp tie_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode oddCycleInstance, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oddCycle_no] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.StableRoommatesWithTiesMembership
