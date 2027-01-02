/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite real Dirichlet sums with bounded partial sums

For nonnegative exponents, bounding each prefix sum by the same constant
gives a telescoping bound on the tails of the transformed series.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real

/-- The sum of `f(m) m^(-s)` over the positive integers at most `X`. -/
noncomputable def series (f : ℕ → ℝ) (s : ℝ) (X : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 X, f m * (m : ℝ) ^ (-s)

/-- All sums of `f` on `[1,N]` have absolute value at most `Q`. -/
def BoundedSums (f : ℕ → ℝ) (Q : ℝ) : Prop :=
  ∀ N : ℕ, |∑ m ∈ Icc 1 N, f m| ≤ Q

/-- The `i`-th term of the transformed series uses the prefix through `i+1`. -/
noncomputable def abelTerm (f : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  (∑ m ∈ Icc 1 (i+1), f m) * (((i+1 : ℕ) : ℝ) ^ (-s) - ((i+2 : ℕ) : ℝ) ^ (-s))

variable {f : ℕ → ℝ} {s Q : ℝ}

private lemma abel (f : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    series f s N = (∑ i ∈ range N, abelTerm f s i) +
      (∑ m ∈ Icc 1 N, f m) * ((N+1 : ℕ) : ℝ) ^ (-s) := by
  induction N with
  | zero => simp [series]
  | succ n ih =>
    have h : insert (n+1) (Icc 1 n) = Icc 1 (n+1) :=
      insert_Icc_right_eq_Icc_succ (Nat.succ_pos n)
    rw [sum_range_succ, abelTerm]
    unfold series at *
    rw [← h, sum_insert (by simp), sum_insert (by simp), ih]
    ring

private lemma step (hs : 0 ≤ s) (n : ℕ) :
    ((n+2 : ℕ) : ℝ) ^ (-s) ≤ ((n+1 : ℕ) : ℝ) ^ (-s) :=
  rpow_le_rpow_of_nonpos (by positivity) (by gcongr; omega) (by linarith)

/-- If the prefix sums are bounded by `Q`, the sum of the first `N` transformed terms differs
from the original Dirichlet sum through `M ≤ N` by at most `2Q (M+1)^(-s) - Q (N+1)^(-s)`
for `s ≥ 0`. -/
theorem BoundedSums.abel_bound (h : BoundedSums f Q) (hs : 0 ≤ s)
    {M N : ℕ} (hm : M ≤ N) :
    |(∑ i ∈ range N, abelTerm f s i) - series f s M| +
      Q * ((N+1 : ℕ) : ℝ) ^ (-s) ≤ 2 * Q * ((M+1 : ℕ) : ℝ) ^ (-s) := by
  induction N, hm using Nat.le_induction with
  | base =>
    rw [abel, sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ((M+1 : ℕ) : ℝ) ^ (-s))]
    linarith [mul_le_mul_of_nonneg_right (h M) (by positivity : 0 ≤ ((M+1 : ℕ) : ℝ) ^ (-s))]
  | succ n _ ih =>
    have h₁ : |abelTerm f s n| ≤ Q * (((n+1 : ℕ) : ℝ) ^ (-s) - ((n+2 : ℕ) : ℝ) ^ (-s)) := by
      rw [abelTerm, abs_mul, abs_of_nonneg (sub_nonneg.mpr (step hs n))]
      exact mul_le_mul_of_nonneg_right (h _) (sub_nonneg.mpr (step hs n))
    rw [sum_range_succ, add_sub_right_comm]
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    linarith

/-- If the prefix sums are bounded by `Q`, the difference of the Dirichlet sums
through `M ≤ N` is bounded in absolute value by `2Q (M+1)^(-s)` for `s ≥ 0`. -/
theorem BoundedSums.tail (h : BoundedSums f Q) (hs : 0 ≤ s)
    {M N : ℕ} (hm : M ≤ N) :
    |series f s N - series f s M| ≤ 2 * Q * ((M+1 : ℕ) : ℝ) ^ (-s) := by
  rw [abel f s N, add_sub_right_comm]
  refine (abs_add_le _ _).trans (le_trans ?_ (h.abel_bound hs hm))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N+1 : ℕ) : ℝ) ^ (-s))]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (h _) (by positivity)) _

end MathlibExt.NumberTheory.BoundedTernary
