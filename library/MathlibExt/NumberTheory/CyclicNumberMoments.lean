/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.OppermannCyclicNumbers

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import MathlibExt.NumberTheory.SumsOfCyclicNumbers

/-!
# Moments of the cyclic numbers

For natural numbers `j ≥ 1` and `k`, the `k`-th moment of the first `n` cyclic numbers is
asymptotic, as `n` tends to infinity, to an explicit multiple of the power `k / j` of their `j`-th
moment.
-/

open Asymptotics Filter

namespace MetaMathlibExt

/-- **Relation between the moments of the cyclic numbers.** Let $c_1 < c_2 < \cdots$ be the
cyclic numbers in increasing order, so $c_1 = 1$, and for $n \ge 1$ and a natural number $k$ let
$\mu'(c,n,k) = \frac{1}{n} \sum_{i=1}^{n} c_i^k$ be the $k$-th moment of $c_1, \dots, c_n$. Then
for all natural numbers $j \ge 1$ and $k$, as $n \to \infty$,
$$
\mu'(c,n,k) \sim \frac{(j+1)^{k/j}}{k+1} \, \mu'(c,n,j)^{k/j}.
$$

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1 (`integers-2025-A23-thm-1`). -/
public theorem cyclicNumbers_moment_isEquivalent_moment_rpow (j k : ℕ) (hj : 1 ≤ j) :
    let c : ℕ → ℝ := fun n => (Nat.nth IsCyclicNumber (n - 1) : ℝ)
    let μ : ℕ → ℕ → ℝ := fun n k => (∑ i ∈ Finset.Icc 1 n, c i ^ k) / n
    IsEquivalent atTop (fun n => μ n k)
      (fun n => ((j : ℝ) + 1) ^ ((k : ℝ) / j) / (k + 1) * μ n j ^ ((k : ℝ) / j)) := by
  intro c μ
  have hc (n : ℕ) : 0 ≤ c n := Nat.cast_nonneg _
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Every moment, the zeroth included, is asymptotic to a multiple of a power of the last term.
  have hμ (m : ℕ) : (fun n ↦ μ n m) ~[atTop] fun n ↦ c n ^ m / (m + 1) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · refine IsEquivalent.refl.congr_left ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [μ, hn]
    · refine ((sum_pow_cyclicNumbers_isEquivalent m hm).1.div
        (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ)))).congr_right ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp only [c, Pi.div_apply]
      field_simp
  have hpow := (hμ j).rpow (r := (k : ℝ) / j)
    fun n ↦ div_nonneg (pow_nonneg (hc n) j) (by positivity)
  refine (hμ k).trans (((IsEquivalent.refl (u := fun _ : ℕ ↦
    ((j : ℝ) + 1) ^ ((k : ℝ) / j) / (k + 1))).mul hpow).congr_right (.of_forall fun n ↦ ?_)).symm
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.div_rpow (pow_nonneg (hc n) j) (by positivity), ← Real.rpow_natCast_mul (hc n),
    mul_div_cancel₀ _ hj0, Real.rpow_natCast]
  field_simp

end MetaMathlibExt
