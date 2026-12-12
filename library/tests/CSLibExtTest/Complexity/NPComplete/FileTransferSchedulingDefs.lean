/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FileTransferSchedulingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices with port constraints `p`, two unit files between them, and makespan bound
`K`. -/
private abbrev twoFiles (p : ℕ) (K : ℕ) : FileTransferSchedulingInstance :=
  (2, [(0, 1, 1), (0, 1, 1)], [p, p], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : FileTransferSchedulingInstance) :
    fileTransferSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ FileTransferSchedulingFeasible i := by
  simp [fileTransferSchedulingDec, bitDecode_bitEncode]

/-- One port per vertex: file `e` is sent at time `e`, both done by `2`. -/
private theorem twoFiles_feasible : FileTransferSchedulingFeasible (twoFiles 1 2) := by
  refine ⟨fun e => e.1, by decide, fun v hv t => ?_⟩
  change v < 2 at hv
  by_cases ht : t < 2
  · interval_cases v <;> interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun e _ => by
      have he : e.1 < 2 := e.2
      have hl : ([(0, 1, 1), (0, 1, 1)] : List (ℕ × ℕ × ℕ))[e].2.2 = 1 := by fin_cases e <;> rfl
      dsimp only; omega]
    simp

/-- With bound `1` both files are in transfer at time `0`, using two ports at vertex `0`. -/
private theorem twoFiles_infeasible : ¬ FileTransferSchedulingFeasible (twoFiles 1 1) := by
  rintro ⟨s, hK, hport⟩
  have a := hK 0
  have b := hK 1
  change s 0 + 1 ≤ 1 at a
  change s 1 + 1 ≤ 1 at b
  have h := hport 0 (by decide) 0
  have hz : ∀ e, s e = 0 := fun e => by
    have h := hK e
    fin_cases e <;> (change s _ + 1 ≤ 1 at h; omega)
  simp only [hz] at h
  exact absurd h (by decide)

/-- Two ports per vertex let both files move at once. -/
example : FileTransferSchedulingFeasible (twoFiles 2 1) := by
  refine ⟨fun _ => 0, by decide, fun v hv t => ?_⟩
  change v < 2 at hv
  by_cases ht : t < 1
  · interval_cases v <;> interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun e _ => by
      have hl : ([(0, 1, 1), (0, 1, 1)] : List (ℕ × ℕ × ℕ))[e].2.2 = 1 := by fin_cases e <;> rfl
      dsimp only; omega]
    simp

/-- A missing port constraint reads as `0` (`List.getD`): a vertex without one admits no
transfer. -/
example : ¬ FileTransferSchedulingFeasible (2, [(0, 1, 1)], [], 1) := by
  rintro ⟨s, hK, hport⟩
  have a := hK 0
  change s 0 + 1 ≤ 1 at a
  have h := hport 0 (by decide) 0
  have hz : ∀ e, s e = 0 := fun e => by
    have h := hK e
    fin_cases e; change s _ + 1 ≤ 1 at h; omega
  simp only [hz] at h
  exact absurd h (by decide)

/-- The decision problem accepts the encoding of `twoFiles 1 2`. -/
example : fileTransferSchedulingDec (bitEncode (twoFiles 1 2)) = true := by
  have hw : WellFormed (twoFiles 1 2) := by unfold WellFormed; decide
  simp [fileTransferSchedulingDec, bitDecode_bitEncode, hw, twoFiles_feasible]

/-- It rejects the encoding of the well-formed instance `twoFiles 1 1`. -/
example : WellFormed (twoFiles 1 1) ∧
    fileTransferSchedulingDec (bitEncode (twoFiles 1 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [fileTransferSchedulingDec, bitDecode_bitEncode, twoFiles_infeasible]

/-- Malformed but feasible: a file from vertex `0` to itself still fits its one port, and the
decision problem rejects the instance only through `WellFormed`. -/
example : FileTransferSchedulingFeasible (1, [(0, 0, 1)], [1], 1) ∧
    fileTransferSchedulingDec
      (bitEncode ((1, [(0, 0, 1)], [1], 1) : FileTransferSchedulingInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0, 1)], [1], 1) : FileTransferSchedulingInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, fun v hv t => ?_⟩, ?_⟩
  · change v < 1 at hv
    exact (Finset.card_le_univ _).trans (by interval_cases v; decide)
  · simp [fileTransferSchedulingDec, bitDecode_bitEncode, hw]

/-- Malformed: a file of length `0`, a port count per vertex missing, or a port constraint
`0`. -/
example : ¬ WellFormed ((2, [(0, 1, 0)], [1, 1], 1) : FileTransferSchedulingInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1)], [1], 1) : FileTransferSchedulingInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1)], [1, 0], 1) : FileTransferSchedulingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : fileTransferSchedulingDec [true] = false := by
  have h : bitDecode (α := FileTransferSchedulingInstance) [true] = none := rfl
  simp [fileTransferSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling
