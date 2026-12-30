/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

@[expose] public section

/-- For natural numbers $k \le n$, the reciprocal of $\binom{n}{k}$ is $\frac{n+1}{n+2}$
times the sum of the reciprocals of the entries at $k$ and $k+1$ in row $n+1$. -/
private theorem recip_choose_split (n k : ℕ) (hk : k ≤ n) :
    ((Nat.choose n k : Rat))⁻¹
      = (((n : Rat) + 1) / ((n : Rat) + 2))
        * (((Nat.choose (n + 1) k : Rat))⁻¹
            + ((Nat.choose (n + 1) (k + 1) : Rat))⁻¹) := by
  have h₁ := congrArg (Nat.cast : ℕ → Rat) (Nat.choose_mul_succ_eq n k)
  have h₂ := congrArg (Nat.cast : ℕ → Rat) (Nat.add_one_mul_choose_eq n k)
  push_cast [Nat.cast_sub (Nat.le_succ_of_le hk)] at h₁ h₂
  have : (n.choose k : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk)
  have : ((n + 1).choose k : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.le_succ_of_le hk))
  have : ((n + 1).choose (k + 1) : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.succ_le_succ hk))
  have : (n : Rat) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  field_simp
  linear_combination -((n + 1).choose (k + 1) : Rat) * h₁ - ((n + 1).choose k : Rat) * h₂

/-- Left-hand recurrence: summing `recip_choose_split` over `k` expresses the
`n`-sum through two shifted copies of the `(n + 1)`-sum, each equal to that
sum minus its endpoint value `1`, and solving for the `(n + 1)`-sum gives the
recurrence. -/
private theorem lhs_recurrence (n : ℕ) :
    (Finset.range (n + 1 + 1)).sum (fun k => ((Nat.choose (n + 1) k : Rat))⁻¹)
      = 1 + ((((n : Rat) + 2) / (2 * ((n : Rat) + 1)))
        * ((Finset.range (n + 1)).sum (fun k => ((Nat.choose n k : Rat))⁻¹))) := by
  let f (k : ℕ) := ((n + 1).choose k : Rat)⁻¹
  have hlast := Finset.sum_range_succ f (n + 1)
  have hfirst := Finset.sum_range_succ' f (n + 1)
  simp [f] at hlast hfirst
  have hsum := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl
    fun k hk => recip_choose_split n k (Finset.mem_range_succ_iff.mp hk)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [hsum, eq_sub_of_add_eq hlast.symm, eq_sub_of_add_eq hfirst.symm]
  have : (n : Rat) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have : (n : Rat) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  field_simp
  ring

/-- Right-hand recurrence: peeling the top term off the `Icc` sum writes the
`(n + 1)`-side through the `n`-side, and the new top term cancels the leading
prefactor to leave exactly `1` plus the expected multiple. -/
private theorem rhs_recurrence (n : ℕ) :
    (((n : Rat) + 2) / (2 : Rat) ^ (n + 1 + 1))
        * ((Finset.Icc 1 (n + 1 + 1)).sum (fun k => (2 : Rat) ^ k / (k : Rat)))
      = 1 + ((((n : Rat) + 2) / (2 * ((n : Rat) + 1)))
        * ((((n : Rat) + 1) / (2 : Rat) ^ (n + 1))
          * ((Finset.Icc 1 (n + 1)).sum
            (fun k => (2 : Rat) ^ k / (k : Rat))))) := by
  have : (n : Rat) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have : (n : Rat) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add n 2, Nat.cast_ofNat, pow_succ _ (n + 1)]
  field_simp
  ring

/-- **Staver's identity for reciprocal binomial sums.** For every natural number $n$, the
following identity between rational numbers holds:

$$\sum_{k=0}^{n} \binom{n}{k}^{-1} = \frac{n+1}{2^{n+1}} \sum_{k=1}^{n+1} \frac{2^k}{k}.$$

Both sides satisfy the recurrence $F(n+1) = 1 + \frac{n+2}{2(n+1)} F(n)$ and both equal $1$ at
$n = 0$, so the identity follows by induction on $n$.

Source: stable record `jis_grounded_c6a8cb740924fc3bd0e3537c`, concept
`jis_dep_885d07be0a43a0e708255663`.

Source: <https://cs.uwaterloo.ca/journals/JIS/VOL14/Sprugnoli/sprugnoli4.tex>.
Source SHA-256: `ae40930a75b3cf8f936a17aa41ee135b01fca41ec402a441f0cf3b0ffdc50111`.
Definition lines 115-125, span SHA
`32e139d381bbe240e14ebcd608096af53038b9b0943d71ed20ce5a97e2cb32ab`.
Formula lines 231-236, span SHA
`b302dbad07d413045e3022c045503c521bbcfeeec710cc24ff4950d9825da66d`.
The left side expands `S_n^(0)`, the sum of reciprocal binomial coefficients.
All arithmetic is rational (`Rat` division and inverses); the statement holds for
all `n : Nat`, so the edge case `n = 0` is included. -/
public theorem staver_reciprocal_binomial_sum (n : Nat) :
    (Finset.range (n + 1)).sum (fun k => ((Nat.choose n k : Rat))⁻¹) =
      ((n + 1 : Rat) / (2 : Rat) ^ (n + 1)) *
        (Finset.Icc 1 (n + 1)).sum (fun k => (2 : Rat) ^ k / (k : Rat)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL := lhs_recurrence n
    have hR := rhs_recurrence n
    simp only [Nat.cast_succ] at ih ⊢
    have h2 : ((n : Rat) + 1) + 1 = (n : Rat) + 2 := by ring
    rw [h2] at ⊢
    rw [hL, hR, ih]

end

end MetaMathlibExt
