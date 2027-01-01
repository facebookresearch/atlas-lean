/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ApprovalBriberyMemNP
import all CSLibExt.Complexity.NPComplete.ApprovalBriberyMemNP

/-! # APPROVAL BRIBERY belongs to NP: instances

Three candidates and two voters: candidate `0` has one approval and candidate `1` two. Bribing
the second voter into approving `0` alone makes `0` a winner. With no bribe allowed, `0` cannot
win. A ballot with the wrong number of entries is malformed. The new ballots of the bribe pass the
check with one bribe and fail it with none; new ballots that leave `1` ahead, that skip a voter or
that skip a candidate fail it. -/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

-- One bribe suffices: the new ballots give `0` two approvals and `1` one.
example : approvalBriberyDec
    (bitEncode ((3, [[true, true, false], [false, true, false]], 0, 1) :
      ApprovalBriberyInstance)) = true := by
  simp only [approvalBriberyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [[true, true, false], [true, false, false]], rfl,
    by decide, by decide, ?_⟩
  unfold IsApprovalWinner
  decide

-- With no bribe the ballots stay as they are, and `1` has more approvals than `0`.
example : approvalBriberyDec
    (bitEncode ((3, [[true, true, false], [false, true, false]], 0, 0) :
      ApprovalBriberyInstance)) = false := by
  simp only [approvalBriberyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, V', hlen, -, hk, hwin⟩
  match V', hlen, hk, hwin with
  | [a, b], _, hk, hwin =>
    simp only [List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
      decide_not, Nat.le_zero, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero,
      imp_false, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_not] at hk
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hk
    have := hwin 1 (by decide)
    revert this
    decide

-- A ballot with two entries for three candidates.
example : approvalBriberyDec
    (bitEncode ((3, [[true, false]], 0, 1) : ApprovalBriberyInstance)) = false := by
  simp only [approvalBriberyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hV, -⟩, -⟩
  exact absurd (hV _ List.mem_cons_self) (by decide)

-- The new ballots of the bribe pass the check: only the second one changes.
example : check ((3, [[true, true, false], [false, true, false]], 0, 1),
    [[true, true, false], [true, false, false]]) = true := by
  decide

-- With no bribe allowed, the same ballots fail.
example : check ((3, [[true, true, false], [false, true, false]], 0, 0),
    [[true, true, false], [true, false, false]]) = false := by
  decide

-- The old ballots fail: `1` has more approvals than `0`.
example : check ((3, [[true, true, false], [false, true, false]], 0, 1),
    [[true, true, false], [false, true, false]]) = false := by
  decide

-- Without a ballot of the second voter, or without the entry for candidate `2` in a ballot, the
-- check fails.
example : check ((3, [[true, true, false], [false, true, false]], 0, 1),
    [[true, true, false]]) = false := by
  decide

example : check ((3, [[true, true, false], [false, true, false]], 0, 1),
    [[true, true, false], [true, false]]) = false := by
  decide

-- Without voters, the empty list of new ballots passes when `p` is a candidate and fails when `p`
-- is not.
example : check ((3, [], 0, 0), []) = true := by
  decide

example : check ((3, [], 3, 0), []) = false := by
  decide

#print axioms approvalBribery_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

end
