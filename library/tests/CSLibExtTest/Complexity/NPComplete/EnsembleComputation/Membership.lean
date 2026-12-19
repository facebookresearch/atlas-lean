/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EnsembleComputation.Membership

/-!
# ENSEMBLE COMPUTATION NP membership tests

The tests run the certificate check on two members built from singletons and on a member built
in two operations, and reject certificates with more than `J` rows, with an operand that is
neither a singleton nor a later row, for a singleton member, for a member listed twice, and for
`J = 0`. They extract feasibility from a passing certificate and run the raw verifier on encoded
inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.EnsembleComputation.Membership

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation.Verification

/-- `{1, 2} = {1} ∪ {2}` and `{0, 1} = {0} ∪ {1}`, last operation first. -/
private def pairRows : List (List ℕ) := [[2, 5], [0, 3]]

private theorem pair_ok : ok 3 2 [[0, 1], [1, 2]] pairRows = true := by decide

private theorem pair_over_bound : ok 3 1 [[0, 1], [1, 2]] pairRows = false := by decide

/-- `{0, 1, 2} = {0, 1} ∪ {2}`, whose first operand is the later row `{0, 1} = {0} ∪ {1}`. -/
private theorem chain_ok : ok 3 2 [[0, 1, 2]] [[0, 2, 5], [0, 3]] = true := by decide

private theorem chain_missing_row : ok 3 2 [[0, 1, 2]] [[0, 2, 5]] = false := by decide

private theorem singleton_rejected : ok 3 2 [[1]] [[3]] = false := by decide

private theorem repeated_member_rejected : ok 3 2 [[0, 1], [0, 1]] [[0, 3]] = false := by decide

private theorem zero_bound_rejected : ok 3 0 [] [] = false := by decide

private theorem pair_feasible : EnsembleComputationFeasible (3, [[0, 1], [1, 2]], 2) :=
  (ok_sound (W := pairRows) pair_ok).2

private theorem raw_accepts :
    check (bitEncode ((3, [[0, 1], [1, 2]], 2) : EnsembleComputationInstance))
      (bitEncode pairRows) = true :=
  (check_iff _ _).mpr ⟨3, [[0, 1], [1, 2]], 2, pairRows, bitDecode_bitEncode _,
    bitDecode_bitEncode _, pair_ok⟩

private theorem raw_rejects_over_bound :
    check (bitEncode ((3, [[0, 1], [1, 2]], 1) : EnsembleComputationInstance))
      (bitEncode pairRows) = false := by
  rw [Bool.eq_false_iff, ne_eq, check_iff]
  rintro ⟨m, C, J, W, hx, hw, hok⟩
  simp only [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq] at hx hw
  obtain ⟨rfl, rfl, rfl⟩ := hx
  subst hw
  simp [pair_over_bound] at hok

end CSLibExtTest.Complexity.NPComplete.EnsembleComputation.Membership
