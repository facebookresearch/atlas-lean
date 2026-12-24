/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# Tests for proportional approval voting winner determination

These tests exercise a fractional winning score, malformed input rejection,
and the specialization of NP-hardness to independent set.
-/

namespace CSLibExtTest.Complexity.NPComplete.ProportionalApprovalVotingWinner

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner
open Cslib.Complexity.Karp

private def election : ProportionalApprovalVotingWinnerInstance :=
  (3, [[0, 1], [1, 2], [0]], 2, 7, 2)

example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    ComplexityTheory.IsPolyTime R ∧
      ∃ w, w.length ≤ p.eval (bitEncode election).length ∧ R (bitEncode election, w) := by
  obtain ⟨p, R, hR, h⟩ := proportionalApprovalVotingWinner_npComplete.1
  refine ⟨p, R, hR, (h (bitEncode election)).mp ?_⟩
  simp only [proportionalApprovalVotingWinnerDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by norm_num [election, WellFormed], {⟨0, by decide⟩, ⟨1, by decide⟩}, rfl, ?_⟩
  norm_num [election, pavScore, Finset.filter_insert, Finset.filter_singleton, harmonic_succ]

example : proportionalApprovalVotingWinnerDec
    (bitEncode ((3, [[0, 1], [1, 1], [0]], 2, 7, 2) :
      ProportionalApprovalVotingWinnerInstance)) = false := by
  simp [proportionalApprovalVotingWinnerDec, bitDecode_bitEncode, WellFormed]

example : Cslib.CookLevin.PolyManyOneRed indSetDec proportionalApprovalVotingWinnerDec :=
  proportionalApprovalVotingWinner_npComplete.2 _ indSetDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.ProportionalApprovalVotingWinner
