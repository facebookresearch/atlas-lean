/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BayesianStackelbergCommitmentMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Bayesian commitment certificate tests

A uniform mixture makes the two responses tie. The leader earns exactly the threshold
`1 / 2` against response `1`, but earns zero against response `0`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment

open MetaMathlibExt.BitstringEncoding

private abbrev tied : Game :=
  (2, 2, [3], [[(0, 0), (1, 0)], [(0, 0), (0, 0)]],
    [[[(1, 0), (0, 0)], [(0, 0), (1, 0)]]], ((1, 0), 2))

private theorem atThreshold : valid tied ([1, 1], [1]) := by
  refine ⟨by unfold WellFormed; decide, rfl, by decide, by decide, ?_⟩
  -- Both the threshold row and every best-response row hold with equality.
  intro r
  apply le_of_eq
  rw [Fin.sum_univ_two]
  rcases r with _ | ⟨θ, j⟩
  · norm_num [tied, coeff, payoff, val, Types, Fin.sum_univ_one]
  · change Fin 1 at θ
    change Fin 2 at j
    fin_cases θ
    fin_cases j <;> norm_num [tied, coeff, payoff, val]

private theorem zeroTotal : ¬ valid tied ([0, 0], [1]) := by
  intro h
  exact (by decide : ¬ 0 < [0, 0].sum) h.2.2.1

private theorem outOfRange : ¬ valid tied ([1, 1], [2]) := by
  intro h
  exact (by decide : ¬ (2 : ℕ) < 2) (h.2.2.2.1 ⟨0, by decide⟩)

example : check tied ([1, 1], [1]) = true := (check_iff _ _).mpr atThreshold

example : check tied ([0, 0], [1]) = false := by
  simpa only [← Bool.not_eq_true, check_iff] using zeroTotal

example : check tied ([1, 1], [2]) = false := by
  simpa only [← Bool.not_eq_true, check_iff] using outOfRange

-- The other tied response misses the threshold; with weights 2:1, response 1 is not best.
example : check tied ([1, 1], [0]) = false := by decide
example : check tied ([2, 1], [1]) = false := by decide

-- The paired decoder rejects a malformed certificate or game before running the check.
example : bitDecode (α := Game × Cert) (delimit (bitEncode tied) ++ [true]) = none := by
  decide +kernel

example : bitDecode (α := Game × Cert)
    (delimit [true] ++ bitEncode (([1, 1], [1]) : Cert)) = none := rfl

end MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment
