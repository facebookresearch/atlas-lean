/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem inner_Icc_eq_range (n k' v : ℕ) :
    ∑ m ∈ Finset.Icc k' v, Nat.choose v m * Nat.stirlingSecond m k' * n ^ (v - m) =
    ∑ m ∈ Finset.range (v + 1), Nat.choose v m * Nat.stirlingSecond m k' * n ^ (v - m) := by
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  · intro m hm hnm
    simp only [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnm
    have hlt : m < k' := by
      by_contra hcon
      exact hnm ⟨Nat.le_of_not_lt hcon, by omega⟩
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_mul]

private theorem outer_Icc_eq_range (u k : ℕ) (hu : 0 < u) (f : ℕ → ℕ) :
    ∑ n ∈ Finset.Icc 1 k, Nat.stirlingSecond u n * f n =
    ∑ n ∈ Finset.range (k + 1), Nat.stirlingSecond u n * f n := by
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro n hn hnn
    simp only [Finset.mem_range] at hn
    rw [Finset.mem_Icc] at hnn
    have hn0 : n = 0 := by
      by_contra hcon
      have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hcon
      exact hnn ⟨h1, by omega⟩
    subst hn0
    obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [Nat.stirlingSecond_succ_zero, zero_mul]

private theorem inner_succ (n K v : ℕ) :
    ∑ m ∈ Finset.range (v + 1 + 1),
        Nat.choose (v + 1) m * Nat.stirlingSecond m (K + 1) * n ^ (v + 1 - m) =
    (n + (K + 1)) * ∑ m ∈ Finset.range (v + 1),
      Nat.choose v m * Nat.stirlingSecond m (K + 1) * n ^ (v - m) +
    ∑ m ∈ Finset.range (v + 1), Nat.choose v m * Nat.stirlingSecond m K * n ^ (v - m) := by
  have hsplit := Finset.sum_choose_succ_mul (fun i j => Nat.stirlingSecond i (K + 1) * n ^ j) v
  simp only [Nat.cast_id, ← mul_assoc] at hsplit
  rw [hsplit, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp hi), pow_succ, Nat.stirlingSecond_succ_succ]
  ring

private theorem inner_zero (n v : ℕ) :
    ∑ m ∈ Finset.range (v + 1), Nat.choose v m * Nat.stirlingSecond m 0 * n ^ (v - m) = n ^ v := by
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.stirlingSecond_zero, one_mul, Nat.sub_zero, mul_one]
  · intro b _ hb0
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [Nat.stirlingSecond_succ_zero, mul_zero, zero_mul]
  · simp

private theorem inner_zero_succ (n v : ℕ) :
    ∑ m ∈ Finset.range (v + 1 + 1),
        Nat.choose (v + 1) m * Nat.stirlingSecond m 0 * n ^ (v + 1 - m) =
    n * ∑ m ∈ Finset.range (v + 1), Nat.choose v m * Nat.stirlingSecond m 0 * n ^ (v - m) := by
  rw [inner_zero n (v + 1), inner_zero n v, pow_succ']

private theorem stirlingSecond_addition_range (u v : ℕ) (hu : 0 < u) (k : ℕ) :
    Nat.stirlingSecond (u + v) k =
    ∑ n ∈ Finset.range (k + 1), Nat.stirlingSecond u n *
      ∑ m ∈ Finset.range (v + 1), Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m) := by
  induction v generalizing k with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, one_mul,
      Nat.sub_zero, pow_zero, mul_one]
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.stirlingSecond_zero, mul_one,
      Finset.sum_eq_zero, zero_add]
    intro n hn
    rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.sub_pos_of_lt (Finset.mem_range.mp hn)), mul_zero]
  | succ v ih =>
    cases k with
    | zero =>
      obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
      rw [Nat.add_succ, Nat.stirlingSecond_succ_zero, Finset.sum_range_one,
        Nat.stirlingSecond_succ_zero, zero_mul]
    | succ K =>
      rw [Nat.add_succ, Nat.stirlingSecond_succ_succ, ih (K + 1), ih K]
      -- Separate the term at n = K + 1, where the inner Stirling index is zero.
      rw [Finset.sum_range_succ _ (K + 1), Finset.sum_range_succ _ (K + 1),
        Nat.sub_self, inner_zero_succ, mul_add, add_right_comm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (mul_left_comm ..)
      intro n hn
      have hle := Finset.mem_range_succ_iff.mp hn
      rw [Nat.succ_sub hle, inner_succ, ← Nat.add_assoc, Nat.add_sub_of_le hle, mul_add,
        mul_left_comm]

/--
**Addition formula for Stirling numbers of the second kind.** Write $S(n,k)$ for the Stirling
numbers of the second kind. For all natural numbers $u$, $v$ and $k$ with $u > 0$,
$$S(u+v,k) = \sum_{n=1}^{k} S(u,n) \sum_{m=k-n}^{v} \binom{v}{m} S(m,k-n)\, n^{v-m},$$
where an inner sum with $k - n > v$ is empty.

The source does not state the hypothesis $u > 0$, but the formula needs it: for $u = 0$ and
$v = k = 1$ the left side is $S(1,1) = 1$, while every term on the right has the factor
$S(0,1) = 0$.

Source: Grzegorz Rządkowski, "Two Formulas for Successive Derivatives
and Their Applications," Journal of Integer Sequences 12 (2009),
Article 09.8.2, Theorem, equation (ex33), lines 198–204,
https://cs.uwaterloo.ca/journals/JIS/VOL12/Rzadkowski/rzadkowski3.tex
-/
theorem stirlingSecond_addition
    (u v k : ℕ) (hu : 0 < u) :
    Nat.stirlingSecond (u + v) k =
      ∑ n ∈ Finset.Icc 1 k, Nat.stirlingSecond u n *
        ∑ m ∈ Finset.Icc (k - n) v,
          Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m) := by
  have h : ∀ n ∈ Finset.Icc 1 k,
      Nat.stirlingSecond u n *
      (∑ m ∈ Finset.Icc (k - n) v,
        Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m)) =
      Nat.stirlingSecond u n *
      (∑ m ∈ Finset.range (v + 1),
        Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m)) := by
    intro n _
    rw [inner_Icc_eq_range]
  have h1 : (∑ n ∈ Finset.Icc 1 k, Nat.stirlingSecond u n *
      ∑ m ∈ Finset.Icc (k - n) v,
        Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m)) =
      ∑ n ∈ Finset.Icc 1 k, Nat.stirlingSecond u n *
      ∑ m ∈ Finset.range (v + 1),
        Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m) :=
    Finset.sum_congr rfl h
  have houter : (∑ n ∈ Finset.Icc 1 k, Nat.stirlingSecond u n *
      ∑ m ∈ Finset.range (v + 1),
        Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m)) =
      ∑ n ∈ Finset.range (k + 1), Nat.stirlingSecond u n *
      ∑ m ∈ Finset.range (v + 1),
        Nat.choose v m * Nat.stirlingSecond m (k - n) * n ^ (v - m) :=
    outer_Icc_eq_range u k hu _
  rw [h1, houter]
  exact stirlingSecond_addition_range u v hu k

end MetaMathlibExt
