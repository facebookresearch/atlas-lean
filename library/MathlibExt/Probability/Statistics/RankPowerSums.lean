/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Power sums of ranks

The Kruskal–Wallis and Wilcoxon statistics both assign rank `j + 1` to index `j : Fin n`.
The sum of squares proof is taken from `KruskalWallisBounds`.
-/

namespace MathlibExt.Probability.Statistics

-- Keep the integer identity for the complement of a subset of ranks.
public theorem sum_ranks_mul_two (n : ℕ) :
    (∑ j : Fin n, ((j : ℕ) + 1)) * 2 = n * (n + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k + 1)]
  simpa only [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel, mul_comm (n + 1)] using
    Finset.sum_range_id_mul_two (n + 1)

public theorem sum_ranks (n : ℕ) :
    (∑ j : Fin n, ((j : ℕ) + 1 : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
  apply (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).2
  exact_mod_cast sum_ranks_mul_two n

public theorem sum_sq_ranks (n : ℕ) :
    (∑ j : Fin n, ((j : ℕ) + 1 : ℝ) ^ 2) = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

end MathlibExt.Probability.Statistics
