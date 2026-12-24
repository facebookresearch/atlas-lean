/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight

/-! # Tests for NP-completeness of constrained sequencing -/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight

open MetaMathlibExt.BitstringEncoding

example :
    constrainedSequencingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L constrainedSequencingDec :=
  constrainedSequencing_npComplete

-- A zero bound is allowed in the source problem but not in the target. The reduction
-- still preserves acceptance on every bitstring, including noncanonical encodings.
example : Cslib.CookLevin.PolyManyOneRed WeightedTardyJobs.weightedTardyJobsDec
    constrainedSequencingDec :=
  constrainedSequencing_npComplete.2 _ WeightedTardyJobs.weightedTardyJobs_npComplete.1

-- Repeating an index cannot make one job count twice, even if it meets its deadline exactly.
private def single (j : ℕ) : ConstrainedSequencingInstance := (([(1, 1, 7)], 1), [0, 0], j)

example : constrainedSequencingDec (bitEncode (single 1)) = true := by
  have hw : WellFormed (single 1) := by simp [single, WellFormed]
  have hf : ConstrainedSequencingFeasible (single 1) := ⟨[0], .refl _, by decide, by decide⟩
  simp [constrainedSequencingDec, bitDecode_bitEncode, hw, hf]

example : constrainedSequencingDec (bitEncode (single 2)) = false := by
  have hf : ¬ ConstrainedSequencingFeasible (single 2) := by
    rintro ⟨o, hp, _, h⟩
    change o.Perm [0] at hp
    have : o = [0] := by simpa using hp
    subst o
    exact (by decide : ¬ (single 2).2.2 ≤ onTimeInS (single 2).1.1 (single 2).2.1 [0]) h
  simp [constrainedSequencingDec, bitDecode_bitEncode, hf]

end MetaMathlibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight
