/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs released at `0` with weight `1`, the arc `0 → 1`, and bound `K`. -/
private abbrev chain (K : ℕ) : ChainsUnitReleaseWeightedCompletionInstance :=
  ([(0, 1), (0, 1)], [(0, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ChainsUnitReleaseWeightedCompletionInstance) :
    chainsUnitReleaseWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ ChainsUnitReleaseWeightedCompletionFeasible i := by
  simp [chainsUnitReleaseWeightedCompletionDec, bitDecode_bitEncode]

/-- The accessors read the release date and the weight of a job. -/
example : releaseDate ([(3, 4)], [], 0) ⟨0, by decide⟩ = 3 ∧
    weight ([(3, 4)], [], 0) ⟨0, by decide⟩ = 4 := ⟨rfl, rfl⟩

/-- In `chain K` every path runs from job `0` to job `1`. -/
private theorem chain_precedes (K : ℕ) (a b : Job (chain K)) (h : Precedes (chain K) a b) :
    (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
  have harc : ∀ a b, Arc (chain K) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    unfold Arc at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h
  induction h with
  | single h => exact harc _ _ h
  | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩

/-- The single arc is a chain without cycles. -/
private theorem chain_wellFormed (K : ℕ) (hK : K = 3 ∨ K = 2) : WellFormed (chain K) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨by decide, by decide, by decide, fun j h => ?_⟩
    have := chain_precedes _ j j h
    omega

/-- Precedence is the transitive closure of the arcs: with `0 → 1 → 2`, job `0` precedes `2`. -/
example :
    Precedes ([(0, 1), (0, 1), (0, 1)], [(0, 1), (1, 2)], 9) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  .tail (b := (⟨1, by decide⟩ : Fin 3)) (.single (by unfold Arc; decide)) (by unfold Arc; decide)

/-- Job `j` at time `j`: weighted completion `1 + 2 = 3`. -/
private theorem chain_three_feasible : ChainsUnitReleaseWeightedCompletionFeasible (chain 3) :=
  ⟨fun j => j.1, by unfold IsOneProcessorSchedule; decide, by decide,
    fun j k h => by have := chain_precedes 3 j k h; dsimp only; omega, by decide⟩

/-- The arc makes job `1` complete at `2` or later, so the weighted completion is at least
`3`. -/
private theorem chain_two_infeasible :
    ¬ ChainsUnitReleaseWeightedCompletionFeasible (chain 2) := by
  rintro ⟨σ, -, -, hprec, hsum⟩
  have h := hprec ⟨0, by decide⟩ ⟨1, by decide⟩ (.single (by unfold Arc; decide))
  change ∑ j : Fin 2, weight (chain 2) j * (σ j + 1) ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * (σ 0 + 1) + 1 * (σ 1 + 1) ≤ 2 at hsum
  change σ 0 + 1 ≤ σ 1 at h
  omega

/-- A job cannot start before its release date: released at `1`, a unit job of weight `1`
completes at `2`, over the bound `1`. -/
example : ¬ ChainsUnitReleaseWeightedCompletionFeasible ([(1, 1)], [], 1) := by
  rintro ⟨σ, -, hr, -, hsum⟩
  have r := hr ⟨0, by decide⟩
  change ∑ j : Fin 1, weight ([(1, 1)], [], 1) j * (σ j + 1) ≤ 1 at hsum
  rw [Fin.sum_univ_one] at hsum
  change 1 * (σ 0 + 1) ≤ 1 at hsum
  change 1 ≤ σ 0 at r
  omega

/-- The decision problem accepts the encoding of `chain 3`. -/
example : chainsUnitReleaseWeightedCompletionDec (bitEncode (chain 3)) = true := by
  simp [chainsUnitReleaseWeightedCompletionDec, bitDecode_bitEncode,
    chain_wellFormed 3 (.inl rfl), chain_three_feasible]

/-- It rejects the encoding of the well-formed instance `chain 2`. -/
example : WellFormed (chain 2) ∧
    chainsUnitReleaseWeightedCompletionDec (bitEncode (chain 2)) = false :=
  ⟨chain_wellFormed 2 (.inr rfl), by
    simp [chainsUnitReleaseWeightedCompletionDec, bitDecode_bitEncode, chain_two_infeasible]⟩

/-- Malformed but feasible: an arc naming a missing job constrains no job, so a schedule meets
the bound, and the decision problem rejects the instance only through `WellFormed`. -/
example : ChainsUnitReleaseWeightedCompletionFeasible ([(0, 1)], [(0, 5)], 1) ∧
    chainsUnitReleaseWeightedCompletionDec
      (bitEncode (([(0, 1)], [(0, 5)], 1) : ChainsUnitReleaseWeightedCompletionInstance)) =
        false := by
  have hw : ¬ WellFormed
      (([(0, 1)], [(0, 5)], 1) : ChainsUnitReleaseWeightedCompletionInstance) :=
    fun h => absurd (h.1 (0, 5) (by decide)).2 (by decide)
  have harc : ∀ a b,
      ¬ Arc (([(0, 1)], [(0, 5)], 1) : ChainsUnitReleaseWeightedCompletionInstance) a b := by
    unfold Arc; decide
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide,
    fun j k h => ?_, by decide⟩, ?_⟩
  · induction h with
    | single h => exact absurd h (harc _ _)
    | tail _ h => exact absurd h (harc _ _)
  · simp [chainsUnitReleaseWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: two arcs leaving one job, two arcs entering one job, or a cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (([(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 2)], 9) :
      ChainsUnitReleaseWeightedCompletionInstance) ∧
    ¬ WellFormed (([(0, 1), (0, 1), (0, 1)], [(0, 2), (1, 2)], 9) :
      ChainsUnitReleaseWeightedCompletionInstance) ∧
    ¬ WellFormed (([(0, 1), (0, 1)], [(0, 1), (1, 0)], 9) :
      ChainsUnitReleaseWeightedCompletionInstance) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2.1 (by decide),
    fun h => h.2.2.2 ⟨0, by decide⟩ (.tail (b := (⟨1, by decide⟩ : Fin 2))
      (.single (by unfold Arc; decide)) (by unfold Arc; decide))⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsUnitReleaseWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := ChainsUnitReleaseWeightedCompletionInstance) [true] = none := rfl
  simp [chainsUnitReleaseWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion
