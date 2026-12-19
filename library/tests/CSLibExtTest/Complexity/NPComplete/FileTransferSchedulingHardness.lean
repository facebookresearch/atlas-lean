/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FileTransferSchedulingHardness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # SAT reduces to FILE TRANSFER SCHEDULING: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

-- The theorem, in the form stated for the problem.
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fileTransferSchedulingDec :=
  satDec_polyManyOneRed_fileTransferScheduling

-- The empty file set on two vertices with one port each and makespan bound `1` is accepted.
example :
    fileTransferSchedulingDec
      (bitEncode ((2, [], [1, 1], 1) : FileTransferSchedulingInstance)) = true := by
  have hw : WellFormed ((2, [], [1, 1], 1) : FileTransferSchedulingInstance) := by
    unfold WellFormed; decide
  have hf : FileTransferSchedulingFeasible ((2, [], [1, 1], 1) : FileTransferSchedulingInstance) :=
    ⟨Fin.elim0, fun e => e.elim0, fun _ _ _ => by simp⟩
  simp [fileTransferSchedulingDec, bitDecode_bitEncode, hw, hf]

-- The empty bit string is rejected.
example : fileTransferSchedulingDec [] = false := rfl

-- Two vertices with two ports each transfer files of lengths `2, 2, 1, 1` within makespan `3`.
example :
    FileTransferSchedulingFeasible
      ((2, [(0, 1, 2), (0, 1, 2), (0, 1, 1), (0, 1, 1)], [2, 2], 3) :
        FileTransferSchedulingInstance) := by
  let s : Fin 4 → ℕ := fun e => if e.val < 2 then 0 else 2
  refine ⟨s, ?_, fun v hv t => ?_⟩
  · intro e
    fin_cases e <;> decide
  · change v < 2 at hv
    by_cases ht : t < 3
    · interval_cases v <;> interval_cases t <;> decide
    · rw [Finset.filter_false_of_mem fun e _ => by
        have h : s e +
            ([(0, 1, 2), (0, 1, 2), (0, 1, 1), (0, 1, 1)] : List (ℕ × ℕ × ℕ))[e].2.2 ≤ 3 := by
          fin_cases e <;> simp [s]
        dsimp only
        omega]
      simp

-- Three files of length `2` between two vertices with two ports each cannot finish by `3`:
-- every file starts at `0` or `1`, so all three are active at time `1`.
example :
    ¬ FileTransferSchedulingFeasible
      ((2, [(0, 1, 2), (0, 1, 2), (0, 1, 2)], [2, 2], 3) :
        FileTransferSchedulingInstance) := by
  rintro ⟨s, hK, hport⟩
  have h1 : ∀ e : Fin 3, s e ≤ 1 ∧ 1 < s e + 2 := fun e => by
    have hk := hK e
    fin_cases e <;> (change s _ + 2 ≤ 3 at hk; omega)
  have h := hport 0 (by decide) 1
  rw [Finset.filter_true_of_mem fun e _ => by
    have he := h1 e
    fin_cases e <;> exact ⟨Or.inl rfl, he⟩] at h
  exact absurd h (by decide)

#print axioms satDec_polyManyOneRed_fileTransferScheduling

end
