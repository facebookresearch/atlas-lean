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

-- Keep the same polynomial-time verifier for all five raw input pairs.
example : ∃ V : List Bool × List Bool → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    V (bitEncode tied, bitEncode (([1, 1], [1]) : Cert)) = true ∧
    V (bitEncode tied, bitEncode (([0, 0], [1]) : Cert)) = false ∧
    V (bitEncode tied, bitEncode (([1, 1], [2]) : Cert)) = false ∧
    V (bitEncode tied, [true]) = false ∧ V ([true], bitEncode (([1, 1], [1]) : Cert)) = false := by
  obtain ⟨V, hp, he⟩ := verifier
  have hx : bitDecode (α := Game) [true] = none := rfl
  have hw : bitDecode (α := Cert) [true] = none := rfl
  refine ⟨V, hp, ?_⟩
  simp only [← Bool.not_eq_true, he, bitDecode_bitEncode, hx, hw, Option.some.injEq,
    reduceCtorEq, false_and, and_false, exists_false, not_false_eq_true, and_true]
  simp [atThreshold, zeroTotal, outOfRange]

end MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment
