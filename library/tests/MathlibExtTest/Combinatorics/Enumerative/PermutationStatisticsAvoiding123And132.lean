/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.PermutationStatisticsAvoiding123And132
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Forgetting the ten statistics recovers the unweighted enumeration -/

namespace MathlibExtTest.PatternPair

open MetaMathlibExt PowerSeries

private noncomputable def unweighted : PowerSeries ℚ :=
  map (MvPolynomial.eval (fun _ : Fin 10 => (1 : ℚ)))
    (classicalStatGF (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]))

-- The empty permutation is counted once; at every subsequent step the first
-- entry is one of the two largest, so the nonempty counts double.
example (n : ℕ) : coeff (n + 1) unweighted = 2 ^ n := by
  let e := PowerSeries.map (MvPolynomial.eval (fun _ : Fin 10 => (1 : ℚ)))
  have eqn := congrArg e classicalStatGF_123_132
  have mapped : (1 - 2 * X) * unweighted = 1 - X := by
    simp only [e, map_mul, map_sub, map_add, map_pow, map_neg, map_one,
      PowerSeries.map_C, PowerSeries.map_X, MvPolynomial.eval_X] at eqn
    unfold unweighted; linear_combination eqn
  have recurrence (k : ℕ) : coeff (k + 1) unweighted - 2 * coeff k unweighted =
      if k = 0 then -1 else 0 := by
    have h := congrArg (coeff (k + 1)) mapped
    by_cases hk : k = 0 <;> simpa [sub_mul, mul_assoc, coeff_one, coeff_X, hk] using h
  have empty : coeff 0 unweighted = 1 := by
    have h := congrArg (coeff 0) mapped
    simpa [sub_mul, mul_assoc, coeff_one, coeff_X] using h
  induction n with
  | zero =>
    have h := recurrence 0
    rw [empty, ite_eq_left rfl] at h
    linear_combination h
  | succ n ih =>
    have h := recurrence (n + 1)
    simp only [Nat.add_one_ne_zero, ite_false] at h
    rw [pow_succ, ← ih]; linear_combination h

-- In length four, distinguishing peaks and left-to-right maxima at weights 2 and 3
-- tests two markers which the unweighted specialization cannot distinguish.
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted in
example : (∑ w ∈ (Finset.univ.filter fun w : Equiv.Perm (Fin 4) =>
    ¬ HasPattern w (pattern3 ![0, 1, 2]) ∧ ¬ HasPattern w (pattern3 ![0, 2, 1])),
    2 ^ permPeaks w * 3 ^ permLeftToRightMaxCount w : ℕ) = 78 := by decide +kernel

end MathlibExtTest.PatternPair
