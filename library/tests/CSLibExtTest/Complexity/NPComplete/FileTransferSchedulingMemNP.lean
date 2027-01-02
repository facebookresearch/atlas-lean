/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FileTransferSchedulingMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# FILE TRANSFER SCHEDULING NP membership tests

The tests decide two files between two centers with one port each, which fit by the bound `3` one
after the other and do not fit when both have length `2`, a file whose endpoints are equal, a
missing port constraint, the bound `0` and an undecodable bit string, and they extract the
verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.FileTransferSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

-- Files of lengths `2` and `1` between the centers `0` and `1`, one port each, bound `3`: the
-- schedule `s = (0, 2)` runs them one after the other.
private def sequential : FileTransferSchedulingInstance := (2, [(0, 1, 2), (0, 1, 1)], [1, 1], 3)

private theorem sequential_accepted :
    fileTransferSchedulingDec (bitEncode sequential) = true := by
  classical
  simp only [fileTransferSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed sequential; decide, ![0, 2],
    fun e => by fin_cases e <;> simp [sequential], fun v hv t => ?_⟩
  have hv' : v < 2 := hv
  have hp : sequential.2.2.1.getD v 0 = 1 := by
    interval_cases v <;> rfl
  rw [hp]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  fin_cases a <;> fin_cases b <;> simp [sequential] at ha hb ⊢ <;> omega

-- Two files of length `2` between the centers `0` and `1`, one port each, bound `3`: they cannot
-- both end by `3` without overlapping at time `1`.
private def overlapping : FileTransferSchedulingInstance := (2, [(0, 1, 2), (0, 1, 2)], [1, 1], 3)

private theorem overlapping_rejected :
    fileTransferSchedulingDec (bitEncode overlapping) = false := by
  classical
  simp only [fileTransferSchedulingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, hK, hport⟩
  have h0 := hK ⟨0, by decide⟩
  have h1 := hK ⟨1, by decide⟩
  have h := hport 0 (by decide) 1
  have hfull : (Finset.univ.filter fun e : Fin overlapping.2.1.length =>
      (overlapping.2.1[e].1 = 0 ∨ overlapping.2.1[e].2.1 = 0) ∧ s e ≤ 1 ∧
        1 < s e + overlapping.2.1[e].2.2) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro e _
    fin_cases e <;> simp [overlapping] at h0 h1 ⊢ <;> omega
  rw [hfull, Finset.card_univ, Fintype.card_fin] at h
  simp [overlapping] at h

-- A file whose endpoints are equal is malformed.
example : fileTransferSchedulingDec
    (bitEncode ((2, [(1, 1, 2)], [1, 1], 3) : FileTransferSchedulingInstance)) = false := by
  classical
  simp only [fileTransferSchedulingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

-- A missing port constraint is malformed.
example : fileTransferSchedulingDec
    (bitEncode ((2, [(0, 1, 2)], [1], 3) : FileTransferSchedulingInstance)) = false := by
  classical
  simp only [fileTransferSchedulingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

-- The bound `K = 0` is malformed.
example : fileTransferSchedulingDec
    (bitEncode ((2, [(0, 1, 2)], [1, 1], 0) : FileTransferSchedulingInstance)) = false := by
  classical
  simp only [fileTransferSchedulingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

example : fileTransferSchedulingDec [true] = false := by
  have hd : bitDecode (α := FileTransferSchedulingInstance) [true] = none := rfl
  simp [fileTransferSchedulingDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sequential).length ∧
      R (bitEncode sequential, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode overlapping).length →
      R (bitEncode overlapping, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := fileTransferScheduling_mem_NP
  refine ⟨p, R, hR, (h _).mp sequential_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode overlapping, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [overlapping_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.FileTransferSchedulingMemNP
