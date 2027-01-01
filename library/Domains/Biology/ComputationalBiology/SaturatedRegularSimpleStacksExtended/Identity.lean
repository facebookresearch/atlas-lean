/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Ratios
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The four weights as sums of Lagrange summands
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **The first weight as a sum of Lagrange summands.** For $k \ge 3$ and
$1 \le t \le k + 1$, the summands of the Lagrange formula that carry the binomial
$\binom{t}{n-2k-2-t+1}$ add up to $\binom{k+1}{t}\binom{2t+k}{t-1}P_1(k,t)$.

Source: derived here. -/
theorem weight_one {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k + 1) :
    2 / ((k + 1 - 1 : ℕ) : ℚ) * termCoeff (k + 1 - 1) 2 1 t +
      2 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 1 1 t =
      ((k + 1).choose t : ℚ) * ((2 * t + k).choose (t - 1) : ℚ) * extendedP1 k t := by
  rw [termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega), extendedP1]
  simp only [descFactorial_cast, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast [Nat.cast_sub ht1, Nat.cast_sub htk, Nat.cast_sub (show 1 ≤ k + 1 by omega),
    Nat.cast_sub (show 2 ≤ k + 1 by omega), Nat.cast_sub (show 3 ≤ k + 1 by omega),
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
    Finset.prod_range_zero]
  have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have ht : (1 : ℚ) ≤ t := by exact_mod_cast ht1
  have a0 : (k : ℚ) + 1 ≠ 0 := by linarith
  have a1 : (k : ℚ) ≠ 0 := by linarith
  have a2 : (k : ℚ) - 1 ≠ 0 := by linarith
  have a3 : (k : ℚ) - 2 ≠ 0 := by linarith
  have c1 : (k : ℚ) + 1 - 1 ≠ 0 := by linarith
  have c2 : (k : ℚ) + 1 - 2 ≠ 0 := by linarith
  have c3 : (k : ℚ) + 1 - 3 ≠ 0 := by linarith
  have b0 : 2 * (t : ℚ) + k ≠ 0 := by linarith
  have b1 : 2 * (t : ℚ) + k - 1 ≠ 0 := by linarith
  have b2 : 2 * (t : ℚ) + k - 2 ≠ 0 := by linarith
  have b3 : 2 * (t : ℚ) + k - 3 ≠ 0 := by linarith
  have b4 : 2 * (t : ℚ) + k - 4 ≠ 0 := by linarith
  have d0 : (k : ℚ) + 2 * t ≠ 0 := by linarith
  have d1 : (k : ℚ) + 2 * t - 1 ≠ 0 := by linarith
  have d2 : (k : ℚ) + 2 * t - 2 ≠ 0 := by linarith
  have d3 : (k : ℚ) + 2 * t - 3 ≠ 0 := by linarith
  have d4 : (k : ℚ) + 2 * t - 4 ≠ 0 := by linarith
  have e1 : (t : ℚ) * 2 + k - 1 ≠ 0 := by linarith
  have f1 : (k : ℚ) + t * 2 - 1 ≠ 0 := by linarith
  have e2 : (t : ℚ) * 2 + k - 2 ≠ 0 := by linarith
  have f2 : (k : ℚ) + t * 2 - 2 ≠ 0 := by linarith
  have e3 : (t : ℚ) * 2 + k - 3 ≠ 0 := by linarith
  have f3 : (k : ℚ) + t * 2 - 3 ≠ 0 := by linarith
  have e4 : (t : ℚ) * 2 + k - 4 ≠ 0 := by linarith
  have f4 : (k : ℚ) + t * 2 - 4 ≠ 0 := by linarith
  have e0 : (t : ℚ) * 2 + k ≠ 0 := by linarith
  have f0 : (k : ℚ) + t * 2 ≠ 0 := by linarith
  simp only [sub_zero, one_mul, mul_one]
  field_simp
  ring

/-- **The second weight as a sum of Lagrange summands.** For $k \ge 3$ and
$1 \le t \le k + 1$, the summands of the Lagrange formula that carry the binomial
$\binom{t}{n-2k-2-t+2}$ add up to $\binom{k+1}{t}\binom{2t+k}{t-1}P_2(k,t)$.

Source: derived here. -/
theorem weight_two {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k + 1) :
    2 / ((k + 1 - 1 : ℕ) : ℚ) * termCoeff (k + 1 - 1) 2 1 t +
      1 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 0 1 t +
      4 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 1 1 t +
      2 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 2 2 t +
      2 / ((k + 1 - 3 : ℕ) : ℚ) * termCoeff (k + 1 - 3) 1 2 t =
      ((k + 1).choose t : ℚ) * ((2 * t + k).choose (t - 1) : ℚ) * extendedP2 k t := by
  rw [termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega), extendedP2]
  simp only [descFactorial_cast, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast [Nat.cast_sub ht1, Nat.cast_sub htk, Nat.cast_sub (show 1 ≤ k + 1 by omega),
    Nat.cast_sub (show 2 ≤ k + 1 by omega), Nat.cast_sub (show 3 ≤ k + 1 by omega),
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
    Finset.prod_range_zero]
  have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have ht : (1 : ℚ) ≤ t := by exact_mod_cast ht1
  have a0 : (k : ℚ) + 1 ≠ 0 := by linarith
  have a1 : (k : ℚ) ≠ 0 := by linarith
  have a2 : (k : ℚ) - 1 ≠ 0 := by linarith
  have a3 : (k : ℚ) - 2 ≠ 0 := by linarith
  have c1 : (k : ℚ) + 1 - 1 ≠ 0 := by linarith
  have c2 : (k : ℚ) + 1 - 2 ≠ 0 := by linarith
  have c3 : (k : ℚ) + 1 - 3 ≠ 0 := by linarith
  have b0 : 2 * (t : ℚ) + k ≠ 0 := by linarith
  have b1 : 2 * (t : ℚ) + k - 1 ≠ 0 := by linarith
  have b2 : 2 * (t : ℚ) + k - 2 ≠ 0 := by linarith
  have b3 : 2 * (t : ℚ) + k - 3 ≠ 0 := by linarith
  have b4 : 2 * (t : ℚ) + k - 4 ≠ 0 := by linarith
  have d0 : (k : ℚ) + 2 * t ≠ 0 := by linarith
  have d1 : (k : ℚ) + 2 * t - 1 ≠ 0 := by linarith
  have d2 : (k : ℚ) + 2 * t - 2 ≠ 0 := by linarith
  have d3 : (k : ℚ) + 2 * t - 3 ≠ 0 := by linarith
  have d4 : (k : ℚ) + 2 * t - 4 ≠ 0 := by linarith
  have e1 : (t : ℚ) * 2 + k - 1 ≠ 0 := by linarith
  have f1 : (k : ℚ) + t * 2 - 1 ≠ 0 := by linarith
  have e2 : (t : ℚ) * 2 + k - 2 ≠ 0 := by linarith
  have f2 : (k : ℚ) + t * 2 - 2 ≠ 0 := by linarith
  have e3 : (t : ℚ) * 2 + k - 3 ≠ 0 := by linarith
  have f3 : (k : ℚ) + t * 2 - 3 ≠ 0 := by linarith
  have e4 : (t : ℚ) * 2 + k - 4 ≠ 0 := by linarith
  have f4 : (k : ℚ) + t * 2 - 4 ≠ 0 := by linarith
  have e0 : (t : ℚ) * 2 + k ≠ 0 := by linarith
  have f0 : (k : ℚ) + t * 2 ≠ 0 := by linarith
  simp only [sub_zero, one_mul, mul_one]
  field_simp
  ring

/-- **The third weight as a sum of Lagrange summands.** For $k \ge 3$ and
$1 \le t \le k + 1$, the summands of the Lagrange formula that carry the binomial
$\binom{t}{n-2k-2-t+3}$ add up to $\binom{k+1}{t}\binom{2t+k}{t-1}P_3(k,t)$.

Source: derived here. -/
theorem weight_three {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k + 1) :
    2 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 1 1 t +
      (-2) / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 2 1 t +
      2 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 2 2 t +
      (-2) / ((k + 1 - 3 : ℕ) : ℚ) * termCoeff (k + 1 - 3) 1 1 t +
      2 / ((k + 1 - 3 : ℕ) : ℚ) * termCoeff (k + 1 - 3) 1 2 t =
      ((k + 1).choose t : ℚ) * ((2 * t + k).choose (t - 1) : ℚ) * extendedP3 k t := by
  rw [termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega), extendedP3]
  simp only [descFactorial_cast, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast [Nat.cast_sub ht1, Nat.cast_sub htk, Nat.cast_sub (show 1 ≤ k + 1 by omega),
    Nat.cast_sub (show 2 ≤ k + 1 by omega), Nat.cast_sub (show 3 ≤ k + 1 by omega),
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
    Finset.prod_range_zero]
  have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have ht : (1 : ℚ) ≤ t := by exact_mod_cast ht1
  have a0 : (k : ℚ) + 1 ≠ 0 := by linarith
  have a1 : (k : ℚ) ≠ 0 := by linarith
  have a2 : (k : ℚ) - 1 ≠ 0 := by linarith
  have a3 : (k : ℚ) - 2 ≠ 0 := by linarith
  have c1 : (k : ℚ) + 1 - 1 ≠ 0 := by linarith
  have c2 : (k : ℚ) + 1 - 2 ≠ 0 := by linarith
  have c3 : (k : ℚ) + 1 - 3 ≠ 0 := by linarith
  have b0 : 2 * (t : ℚ) + k ≠ 0 := by linarith
  have b1 : 2 * (t : ℚ) + k - 1 ≠ 0 := by linarith
  have b2 : 2 * (t : ℚ) + k - 2 ≠ 0 := by linarith
  have b3 : 2 * (t : ℚ) + k - 3 ≠ 0 := by linarith
  have b4 : 2 * (t : ℚ) + k - 4 ≠ 0 := by linarith
  have d0 : (k : ℚ) + 2 * t ≠ 0 := by linarith
  have d1 : (k : ℚ) + 2 * t - 1 ≠ 0 := by linarith
  have d2 : (k : ℚ) + 2 * t - 2 ≠ 0 := by linarith
  have d3 : (k : ℚ) + 2 * t - 3 ≠ 0 := by linarith
  have d4 : (k : ℚ) + 2 * t - 4 ≠ 0 := by linarith
  have e1 : (t : ℚ) * 2 + k - 1 ≠ 0 := by linarith
  have f1 : (k : ℚ) + t * 2 - 1 ≠ 0 := by linarith
  have e2 : (t : ℚ) * 2 + k - 2 ≠ 0 := by linarith
  have f2 : (k : ℚ) + t * 2 - 2 ≠ 0 := by linarith
  have e3 : (t : ℚ) * 2 + k - 3 ≠ 0 := by linarith
  have f3 : (k : ℚ) + t * 2 - 3 ≠ 0 := by linarith
  have e4 : (t : ℚ) * 2 + k - 4 ≠ 0 := by linarith
  have f4 : (k : ℚ) + t * 2 - 4 ≠ 0 := by linarith
  have e0 : (t : ℚ) * 2 + k ≠ 0 := by linarith
  have f0 : (k : ℚ) + t * 2 ≠ 0 := by linarith
  simp only [sub_zero, one_mul, mul_one]
  field_simp
  ring

/-- **The fourth weight as a sum of Lagrange summands.** For $k \ge 3$ and
$1 \le t \le k + 1$, the summands of the Lagrange formula that carry the binomial
$\binom{t}{n-2k-2-t+4}$ add up to $\binom{k+1}{t}\binom{2t+k}{t-1}P_4(k,t)$.

Source: derived here. -/
theorem weight_four {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k + 1) :
    1 / ((k + 1 - 0 : ℕ) : ℚ) * termCoeff (k + 1 - 0) 5 0 t +
      1 / ((k + 1 - 1 : ℕ) : ℚ) * termCoeff (k + 1 - 1) 3 0 t +
      3 / ((k + 1 - 1 : ℕ) : ℚ) * termCoeff (k + 1 - 1) 4 0 t +
      1 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 2 0 t +
      3 / ((k + 1 - 2 : ℕ) : ℚ) * termCoeff (k + 1 - 2) 3 0 t +
      1 / ((k + 1 - 3 : ℕ) : ℚ) * termCoeff (k + 1 - 3) 2 0 t =
      ((k + 1).choose t : ℚ) * ((2 * t + k).choose (t - 1) : ℚ) * extendedP4 k t := by
  rw [termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega),
    termCoeff_eq (by omega) (by omega) ht1 htk (by omega), extendedP4]
  simp only [descFactorial_cast, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast [Nat.cast_sub ht1, Nat.cast_sub htk, Nat.cast_sub (show 1 ≤ k + 1 by omega),
    Nat.cast_sub (show 2 ≤ k + 1 by omega), Nat.cast_sub (show 3 ≤ k + 1 by omega),
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
    Finset.prod_range_zero]
  have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have ht : (1 : ℚ) ≤ t := by exact_mod_cast ht1
  have a0 : (k : ℚ) + 1 ≠ 0 := by linarith
  have a1 : (k : ℚ) ≠ 0 := by linarith
  have a2 : (k : ℚ) - 1 ≠ 0 := by linarith
  have a3 : (k : ℚ) - 2 ≠ 0 := by linarith
  have c1 : (k : ℚ) + 1 - 1 ≠ 0 := by linarith
  have c2 : (k : ℚ) + 1 - 2 ≠ 0 := by linarith
  have c3 : (k : ℚ) + 1 - 3 ≠ 0 := by linarith
  have b0 : 2 * (t : ℚ) + k ≠ 0 := by linarith
  have b1 : 2 * (t : ℚ) + k - 1 ≠ 0 := by linarith
  have b2 : 2 * (t : ℚ) + k - 2 ≠ 0 := by linarith
  have b3 : 2 * (t : ℚ) + k - 3 ≠ 0 := by linarith
  have b4 : 2 * (t : ℚ) + k - 4 ≠ 0 := by linarith
  have d0 : (k : ℚ) + 2 * t ≠ 0 := by linarith
  have d1 : (k : ℚ) + 2 * t - 1 ≠ 0 := by linarith
  have d2 : (k : ℚ) + 2 * t - 2 ≠ 0 := by linarith
  have d3 : (k : ℚ) + 2 * t - 3 ≠ 0 := by linarith
  have d4 : (k : ℚ) + 2 * t - 4 ≠ 0 := by linarith
  have e1 : (t : ℚ) * 2 + k - 1 ≠ 0 := by linarith
  have f1 : (k : ℚ) + t * 2 - 1 ≠ 0 := by linarith
  have e2 : (t : ℚ) * 2 + k - 2 ≠ 0 := by linarith
  have f2 : (k : ℚ) + t * 2 - 2 ≠ 0 := by linarith
  have e3 : (t : ℚ) * 2 + k - 3 ≠ 0 := by linarith
  have f3 : (k : ℚ) + t * 2 - 3 ≠ 0 := by linarith
  have e4 : (t : ℚ) * 2 + k - 4 ≠ 0 := by linarith
  have f4 : (k : ℚ) + t * 2 - 4 ≠ 0 := by linarith
  have e0 : (t : ℚ) * 2 + k ≠ 0 := by linarith
  have f0 : (k : ℚ) + t * 2 ≠ 0 := by linarith
  simp only [sub_zero, one_mul, mul_one]
  field_simp
  ring

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
