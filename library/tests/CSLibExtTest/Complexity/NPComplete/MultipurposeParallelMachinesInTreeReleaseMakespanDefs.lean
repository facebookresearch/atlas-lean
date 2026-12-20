/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

open PrecedenceConstrainedScheduling (Task taskLength Prec)
open ParallelMachinesInTreeReleaseMakespan (ParallelMachinesInTreeReleaseMakespanInstance
  releaseDate)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelMachinesInTreeReleaseMakespanInstance) :
    multipurposeParallelMachinesInTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelMachinesInTreeReleaseMakespanFeasible i := by
  simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode]

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (l : List ℕ) (m K : ℕ) :
    IsStrictOrder (Task (l, m, [], K)) (Prec (l, m, [], K)) where
  irrefl a h := by simp [Prec] at h
  trans a b c h := by simp [Prec] at h

/-- Two unit tasks released at `0`, two machines, no precedence, the bound `1`, and the
eligible machine sets `e`. -/
private abbrev two (e : List (List ℕ)) :
    MultipurposeParallelMachinesInTreeReleaseMakespanInstance :=
  ((([1, 1], 2, [], 1), [0, 0]), e)

/-- `two [[e₀], [e₁]]` is well formed for machines below `2`. -/
private theorem two_wellFormed (e₀ e₁ : ℕ) (h₀ : e₀ < 2) (h₁ : e₁ < 2) :
    WellFormed (two [[e₀], [e₁]]) := by
  refine ⟨⟨⟨?_, ?_, ?_, strictOrder_nil _ _ _, ?_⟩, rfl,
    fun _ a _ h _ => absurd h.1 (by simp [Prec])⟩, rfl, ?_⟩
  · dsimp only [two]; decide
  · dsimp only [two]; decide
  · dsimp only [two]; decide
  · dsimp only [two]; decide
  · simp [h₀, h₁]

/-- Each task on its own machine at `0`: makespan `1`. -/
private theorem split_feasible :
    MultipurposeParallelMachinesInTreeReleaseMakespanFeasible (two [[0], [1]]) := by
  refine ⟨fun _ => 0, fun t => t, ?_, ?_, ?_, fun t t' h => by simp [Prec] at h, ?_⟩
  · unfold eligible; decide
  · unfold taskLength; decide
  · unfold releaseDate; decide
  · unfold taskLength; decide

/-- Both tasks may only use machine `0`, so one of them completes at `2` or later. -/
private theorem shared_infeasible :
    ¬ MultipurposeParallelMachinesInTreeReleaseMakespanFeasible (two [[0], [0]]) := by
  rintro ⟨σ, a, ha, hd, -, -, hK⟩
  have hl : ∀ t, taskLength (two [[0], [0]]).1.1 t = 1 := by unfold taskLength; decide
  have a0 : a 0 = 0 := by simpa [eligible] using ha 0
  have a1 : a 1 = 0 := by simpa [eligible] using ha 1
  have h := hd 0 1 (by decide) (a0.trans a1.symm)
  have k0 := hK 0
  have k1 := hK 1
  rw [hl, hl] at h
  rw [hl] at k0 k1
  change _ ≤ 1 at k0 k1
  omega

/-- The decision problem accepts the encoding of `two [[0], [1]]`. -/
example : multipurposeParallelMachinesInTreeReleaseMakespanDec (bitEncode (two [[0], [1]])) =
    true := by
  simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode,
    two_wellFormed 0 1 (by decide) (by decide), split_feasible]

/-- It rejects the encoding of the well-formed instance `two [[0], [0]]`. -/
example : WellFormed (two [[0], [0]]) ∧
    multipurposeParallelMachinesInTreeReleaseMakespanDec (bitEncode (two [[0], [0]])) = false :=
  ⟨two_wellFormed 0 0 (by decide) (by decide), by
    simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode,
      shared_infeasible]⟩

/-- Unit processing times hold only under `WellFormed`: a task of length `2` is accepted by the
feasibility predicate and rejected by `WellFormed`. -/
example : MultipurposeParallelMachinesInTreeReleaseMakespanFeasible
      ((([2], 1, [], 2), [0]), [[0]]) ∧
    ¬ WellFormed (((([2], 1, [], 2), [0]), [[0]]) :
      MultipurposeParallelMachinesInTreeReleaseMakespanInstance) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, fun t t' h => by simp [Prec] at h, ?_⟩,
    fun h => absurd h.1.1.1 (by decide)⟩
  · unfold eligible; decide
  · unfold taskLength; decide
  · unfold releaseDate; decide
  · unfold taskLength; decide

/-- Malformed: machine `2` of two in an eligible set, and a missing eligible set. -/
example : ¬ WellFormed (two [[0], [2]]) ∧ ¬ WellFormed (two [[0]]) :=
  ⟨fun h => absurd (h.2.2 [2] (by simp)).2 (by simp), fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelMachinesInTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelMachinesInTreeReleaseMakespanInstance) [true] =
      none := rfl
  simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan
