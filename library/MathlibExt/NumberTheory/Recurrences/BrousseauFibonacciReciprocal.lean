/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace MetaMathlibExt

@[expose] public section

private theorem pow_le_fib_pair (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) ∧ 2 ^ m ≤ Nat.fib (2 * m + 2) := by
  induction m with
  | zero => constructor <;> simp
  | succ m ih =>
    obtain ⟨hodd, heven⟩ := ih
    have h1 : Nat.fib (2 * m + 1 + 2) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 1 + 1) :=
      Nat.fib_add_two
    have h1a : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by omega
    have h1b : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    have h2 : Nat.fib (2 * m + 2 + 2) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 2 + 1) :=
      Nat.fib_add_two
    have h2a : 2 * (m + 1) + 2 = 2 * m + 2 + 2 := by omega
    have h2b : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
    have h3 : 2 ^ (m + 1) ≤ Nat.fib (2 * (m + 1) + 1) := by
      rw [h1a, h1, h1b, pow_succ]
      omega
    constructor
    · rw [h1a, h1, h1b, pow_succ]
      omega
    · rw [h2a, h2, h2b]
      omega

private theorem inv_fib_sq_le (k : ℕ) :
    (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2 ≤ 2 * (1 / 2) ^ k := by
  have hpos : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) := by
    have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  rcases Nat.even_or_odd k with hev | hodd
  · obtain ⟨m, hm⟩ := hev
    have hm2 : k = 2 * m := by omega
    have hle : (2 : ℝ) ^ m ≤ (Nat.fib (k + 1) : ℝ) := by
      have hnat : 2 ^ m ≤ Nat.fib (2 * m + 1) := (pow_le_fib_pair m).1
      have heq : 2 * m + 1 = k + 1 := by omega
      rw [heq] at hnat
      exact_mod_cast hnat
    have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (Nat.fib (k + 1) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have h1 : (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2 ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity) hsq
    have h2 : (1 : ℝ) / ((2 : ℝ) ^ m) ^ 2 = (1 / 2) ^ (2 * m) := by
      rw [div_pow, one_pow, ← pow_mul]
      congr 1
      ring
    have h3 : (1 / 2 : ℝ) ^ (2 * m) ≤ 2 * (1 / 2) ^ k := by
      rw [hm2]
      have : (0 : ℝ) ≤ (1 / 2) ^ (2 * m) := by positivity
      linarith
    calc (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2
        ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := h1
      _ = (1 / 2) ^ (2 * m) := h2
      _ ≤ 2 * (1 / 2) ^ k := h3
  · obtain ⟨m, hm⟩ := hodd
    have hm2 : k = 2 * m + 1 := by omega
    have hle : (2 : ℝ) ^ m ≤ (Nat.fib (k + 1) : ℝ) := by
      have hnat : 2 ^ m ≤ Nat.fib (2 * m + 2) := (pow_le_fib_pair m).2
      have heq : 2 * m + 2 = k + 1 := by omega
      rw [heq] at hnat
      exact_mod_cast hnat
    have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (Nat.fib (k + 1) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have h1 : (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2 ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity) hsq
    have heven : (1 : ℝ) / ((2 : ℝ) ^ m) ^ 2 = (1 / 2) ^ (2 * m) := by
      rw [div_pow, one_pow, ← pow_mul]
      congr 1
      ring
    have h2 : (1 : ℝ) / ((2 : ℝ) ^ m) ^ 2 = 2 * (1 / 2) ^ k := by
      rw [heven, hm2, pow_succ (1 / 2 : ℝ) (2 * m)]
      ring
    calc (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2
        ≤ 1 / ((2 : ℝ) ^ m) ^ 2 := h1
      _ = 2 * (1 / 2) ^ k := h2

private theorem term_eq (q k : ℕ) (hq : 0 < q) :
    ((-1 : ℝ) ^ k * Nat.fib (2 * (k + 1) + q)) /
      ((Nat.fib (k + 1) : ℝ) ^ 2 * (Nat.fib (k + 1 + q) : ℝ) ^ 2)
    = (Nat.fib q : ℝ)⁻¹ *
      (((-1 : ℝ) ^ k / (Nat.fib (k + 1) : ℝ) ^ 2) -
       ((-1 : ℝ) ^ (k + q) / (Nat.fib (k + 1 + q) : ℝ) ^ 2)) := by
  have hF1 : (Nat.fib (k + 1) : ℝ) ≠ 0 := by
    have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast ne_of_gt this
  have hF2 : (Nat.fib (k + 1 + q) : ℝ) ≠ 0 := by
    have : 0 < Nat.fib (k + 1 + q) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast ne_of_gt this
  have hFq : (Nat.fib q : ℝ) ≠ 0 := by
    have : 0 < Nat.fib q := Nat.fib_pos.mpr hq
    exact_mod_cast ne_of_gt this
  have hkeyR : (Nat.fib (k + 1 + q) : ℝ) ^ 2 - (Nat.fib q : ℝ) * (Nat.fib (2 * (k + 1) + q) : ℝ)
      = (-1 : ℝ) ^ q * (Nat.fib (k + 1) : ℝ) ^ 2 := by
    have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul q (↑(k + 1 : ℕ))
    rw [← Nat.cast_add, ← Nat.cast_two (R := ℤ), ← Nat.cast_mul, ← Nat.cast_add,
      Nat.add_comm q, Nat.add_comm q] at h
    simp only [Int.fib_natCast, Int.natAbs_natCast] at h
    exact_mod_cast h
  have hpow : (-1 : ℝ) ^ (k + q) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ q := pow_add _ _ _
  field_simp
  rw [hpow]
  linear_combination -(-1 : ℝ) ^ k * hkeyR

private theorem summable_inv_fib_sq :
    Summable (fun k : ℕ => (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2) := by
  apply Summable.of_nonneg_of_le (f := fun k : ℕ => 2 * (1 / 2) ^ k)
  · intro b
    positivity
  · intro b
    exact inv_fib_sq_le b
  · exact summable_geometric_two.mul_left 2

private theorem summable_d : Summable (fun k : ℕ => (-1 : ℝ) ^ k / (Nat.fib (k + 1) : ℝ) ^ 2) := by
  apply Summable.of_norm
  have hcongr : (fun k : ℕ => ‖(-1 : ℝ) ^ k / (Nat.fib (k + 1) : ℝ) ^ 2‖)
      = (fun k : ℕ => (1 : ℝ) / (Nat.fib (k + 1) : ℝ) ^ 2) := by
    funext k
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    rw [norm_pow]
    have hpos : (0 : ℝ) ≤ (Nat.fib (k + 1) : ℝ) := by
      have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      exact_mod_cast le_of_lt this
    rw [Real.norm_of_nonneg hpos]
    rw [inv_eq_one_div]
  rw [hcongr]
  exact summable_inv_fib_sq

private theorem icc_eq_range (q : ℕ) :
    ∑ k ∈ Finset.Icc 1 q, ((-1 : ℝ) ^ (k - 1)) / (Nat.fib k : ℝ) ^ 2
    = ∑ k ∈ Finset.range q, ((-1 : ℝ) ^ k / (Nat.fib (k + 1) : ℝ) ^ 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1), ih, Finset.sum_range_succ]
    have h1 : q + 1 - 1 = q := by omega
    rw [h1]

/-- **Brousseau's alternating series of reciprocal Fibonacci squares.** Let $F_n$ denote the
Fibonacci numbers, with $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = F_{n+1} + F_n$. For every positive
integer $q$, the real series
$\sum_{k \ge 1} (-1)^{k-1} \frac{F_{2k+q}}{F_k^2 \, F_{k+q}^2}$ is unconditionally summable,
with sum $\frac{1}{F_q} \sum_{k=1}^{q} \frac{(-1)^{k-1}}{F_k^2}$.

Adegoke's generalization has a further integer parameter $n$ and assumes that $q$ is even or
$nq$ is odd; this is its case $n = 1$, in which that assumption holds for every positive $q$.

Proves `Wanted` entry `brousseau_fibonacci_reciprocal_sum`.

Source: Kunle Adegoke, "Generalizations of the Reciprocal Fibonacci-Lucas Sums of
Brousseau," Journal of Integer Sequences 21 (2018),
`https://cs.uwaterloo.ca/journals/JIS/VOL21/Adegoke/ade3.tex`, live and bundled
source-file SHA-256 `8feb3648f4ab8f2da4d383821f763b4b57316a8f46343082a2c0d7682912f5d7`;
controlling theorem, equation, and specialization at lines 1135–1148 with exact-span
SHA-256 under LF joining without a terminal LF
`360a38704aab45f8e89f64fb8ffc5f865c5da5316796e5ec28c650318b343dd1`; original reference:
Brother Alfred Brousseau, "Fibonacci-Lucas Infinite Series — Research Topic,"
Fibonacci Quarterly 7 (1969), 211–217, Formula (6), cited at source line 1414; task id:
`jis_grounded_50e651872ff01364d67794b1__brousseau_fibonacci_reciprocal_sum`.
-/
theorem brousseau_fibonacci_reciprocal_sum (q : ℕ) (hq : 0 < q) :
    HasSum
      (fun k : ℕ =>
        ((-1 : ℝ) ^ k * Nat.fib (2 * (k + 1) + q)) /
          ((Nat.fib (k + 1) : ℝ) ^ 2 * (Nat.fib (k + 1 + q) : ℝ) ^ 2))
      ((Nat.fib q : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 q, ((-1 : ℝ) ^ (k - 1)) / (Nat.fib k : ℝ) ^ 2) := by
  have h := summable_d.hasSum
  have htel := h.sub ((hasSum_nat_add_iff' q).mpr h)
  rw [sub_sub_cancel] at htel
  rw [icc_eq_range]
  apply (htel.mul_left (Nat.fib q : ℝ)⁻¹).congr_fun
  intro k
  rw [term_eq q k hq, add_right_comm k q 1]

end

end MetaMathlibExt
