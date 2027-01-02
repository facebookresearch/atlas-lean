/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SeriesProduct
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A finite remainder for power sums

For `0 ≤ s < 1` the scaled discrepancy between the power sum and its integral
is nonpositive and nonincreasing at positive integer cutoffs. For
`1 ≤ N ≤ X`, the decrease from `N` to `X` is at most `(1-s)(N^(-s)-X^(-s))`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real ArithmeticFunction

variable {s : ℝ} {N X : ℕ}

private lemma tangent (hs : 0 ≤ s) (hu : s < 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ (1-s) - y ^ (1-s) ≤ (1-s) * (x-y) * y ^ (-s) := by
  have h := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hu.le) hs hx hy.le
    (show 1 - s + s = 1 by ring)
  have he : y ^ s * y ^ (-s) = 1 := by rw [← rpow_add hy, add_neg_cancel, rpow_zero]
  have he' : y ^ (1-s) = y * y ^ (-s) := by rw [sub_eq_add_neg, rpow_add hy, rpow_one]
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ y ^ (-s))
  rw [mul_assoc, he, mul_one] at h'
  rw [he']
  linarith

/-- The difference between the power sum over `[1,X]` scaled by `1-s` and
the power `X^(1-s)`. -/
@[expose] public noncomputable def discrepancy (s : ℝ) (X : ℕ) : ℝ :=
  (1-s) * series (↑zeta : ArithmeticFunction ℝ) s X - (X : ℝ) ^ (1-s)

private lemma jump (s : ℝ) (n : ℕ) :
    discrepancy s (n+1) - discrepancy s n =
      (1-s) * ((n+1 : ℕ) : ℝ) ^ (-s) - (((n+1 : ℕ) : ℝ) ^ (1-s) - (n : ℝ) ^ (1-s)) := by
  have h : insert (n+1) (Icc 1 n) = Icc 1 (n+1) :=
    insert_Icc_right_eq_Icc_succ (Nat.succ_pos n)
  unfold discrepancy series
  rw [← h, sum_insert (by simp), natCoe_apply, zeta_apply_ne (Nat.succ_ne_zero _),
    Nat.cast_one]
  ring

private lemma telescope (hs : 0 ≤ s) (hu : s < 1) (hn : 0 < N) (hx : N ≤ X) :
    discrepancy s X ≤ discrepancy s N ∧
    discrepancy s N - discrepancy s X ≤ (1-s) * ((N : ℝ) ^ (-s) - (X : ℝ) ^ (-s)) := by
  induction X, hx using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h₁ := tangent hs hu (Nat.cast_nonneg m) (by positivity : 0 < ((m+1 : ℕ) : ℝ))
    have h₂ := tangent hs hu (Nat.cast_nonneg (m+1)) (Nat.cast_pos.mpr (hn.trans_le hm))
    have h₃ := jump s m
    push_cast at *
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

/-- For `0 ≤ s < 1` and positive cutoff, the scaled power sum discrepancy
belongs to `[-1,0]`. -/
public theorem discrepancy_bounds (hs : 0 ≤ s) (hu : s < 1) (hx : 0 < X) :
    -1 ≤ discrepancy s X ∧ discrepancy s X ≤ 0 := by
  obtain ⟨h, h'⟩ := telescope hs hu (by decide : 0 < 1) hx
  have he : discrepancy s 1 = -s := by simp [discrepancy, series]
  rw [he] at h h'
  rw [Nat.cast_one, one_rpow] at h'
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hu.le) (by positivity : 0 ≤ (X : ℝ) ^ (-s))]
  · linarith

private lemma compare (hs : 0 ≤ s) (hu : s < 1)
    (hn : 0 < N) (hx : N ≤ X) {z : ℝ} (hz : N ≤ z) (hz' : z ≤ (N : ℝ) + 1) :
    |(1-s) * series (↑zeta : ArithmeticFunction ℝ) s N - z ^ (1-s) - discrepancy s X| ≤
      (N : ℝ) ^ (-s) := by
  obtain ⟨h, h'⟩ := telescope hs hu hn hx
  have ha := rpow_le_rpow (Nat.cast_nonneg _) hz (sub_nonneg.mpr hu.le)
  have hb := tangent hs hu ((Nat.cast_nonneg _).trans hz) (Nat.cast_pos.mpr hn)
  have hp : 0 ≤ (N : ℝ) ^ (-s) := by positivity
  have hc : (1-s) * (z-N) ≤ 1 := by nlinarith
  unfold discrepancy at *
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hc hp]
  · linarith [mul_nonneg hs hp,
      mul_nonneg (sub_nonneg.mpr hu.le) (by positivity : 0 ≤ (X : ℝ) ^ (-s))]

/-- For `0 ≤ s < 1` and `1 ≤ d ≤ X`, the scaled sum through `⌊X/d⌋` differs
from `(X/d)^(1-s)` plus the discrepancy at `X` by at most `⌊X/d⌋^(-s)`. -/
public theorem power_sum_quotient (hs : 0 ≤ s) (hu : s < 1)
    {d : ℕ} (hd : 0 < d) (hx : d ≤ X) :
    |(1-s) * series (↑zeta : ArithmeticFunction ℝ) s (X/d) -
      ((X : ℝ) / d) ^ (1-s) - discrepancy s X| ≤ ((X / d : ℕ) : ℝ) ^ (-s) := by
  apply compare hs hu (Nat.div_pos hx hd) (Nat.div_le_self _ _)
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X d
  · rw [div_le_iff₀ (by positivity)]
    rw [add_mul, one_mul]
    exact_mod_cast (show X < X / d * d + d from Nat.lt_div_mul_add hd).le

end MathlibExt.NumberTheory.BoundedTernary
