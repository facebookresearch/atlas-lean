/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

section




private theorem aux_stirling (m t : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
      (Nat.stirlingSecond (i + 1) (t + 1) : ℚ)
      = (-1 : ℚ) ^ m * (Nat.stirlingSecond m t : ℚ) := by
  induction m generalizing t with
  | zero => simp [Nat.stirlingSecond_succ_succ]
  | succ m ih =>
    have split := Finset.sum_choose_succ_mul
      (fun i _ => (-1 : ℚ) ^ i * Nat.stirlingSecond (i + 1) (t + 1)) m
    simp only [← mul_assoc] at split
    rw [split, ← Finset.sum_add_distrib]
    -- Combine adjacent terms before applying the induction hypothesis to each column.
    calc
      _ = -((t : ℚ) * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
              Nat.stirlingSecond (i + 1) (t + 1)) +
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
              Nat.stirlingSecond (i + 1) t) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.stirlingSecond_succ_succ (i + 1) t, pow_succ]
        push_cast
        ring
      _ = _ := by
        rw [ih]
        cases t with
        | zero => simp
        | succ j =>
          rw [ih, Nat.stirlingSecond_succ_succ m j, pow_succ]
          push_cast
          ring

private theorem aux_swap (n : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 k, f k j
    = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc j n, f k j := by
  apply Finset.sum_comm'
  intro k j
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

private theorem aux_inner (n j : ℕ) (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n, (n.choose k : ℚ) * (k : ℚ) * (-1 : ℚ) ^ (k - j) *
      (Nat.stirlingSecond k j : ℚ)
    = (n : ℚ) * (-1 : ℚ) ^ (n - j) * (Nat.stirlingSecond (n - 1) (j - 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Clear the common sign before extending the sum to all positive indices.
  apply mul_right_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℚ) ≠ 0))
  rw [mul_right_comm _ _ ((-1 : ℚ) ^ j), mul_assoc _ _ ((-1 : ℚ) ^ j),
    pow_sub_mul_pow _ hjn, Nat.add_sub_cancel, Finset.sum_mul]
  calc
    _ = ∑ k ∈ Finset.Icc 1 (m + 1), ((m + 1).choose k : ℚ) * k * (-1 : ℚ) ^ k *
        Nat.stirlingSecond k j := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_left hj1) ?_ ?_
      · intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
        simp [Nat.stirlingSecond_eq_zero_of_lt (show k < j by omega)]
      · intro k hk
        rw [mul_right_comm _ _ ((-1 : ℚ) ^ j), mul_assoc _ _ ((-1 : ℚ) ^ j),
          pow_sub_mul_pow _ (Finset.mem_Icc.mp hk).1]
    _ = -((m + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
        Nat.stirlingSecond (i + 1) j := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_comm 1 i, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, pow_succ]
      ring
    _ = _ := by
      have h := aux_stirling m (j - 1)
      rw [Nat.sub_add_cancel hj1] at h
      rw [h, pow_succ]
      ring

private theorem aux_Fconv (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
      ((k : ℚ) * ∑ j ∈ Finset.Icc 1 k,
        (((-1 : ℚ) ^ (k - j) * (Nat.factorial (j - 1) : ℚ) *
          (Nat.stirlingSecond k j : ℚ)) / (2 : ℚ) ^ (j - 1)))
      = -((n : ℚ) * ∑ j ∈ Finset.Icc 1 n,
        (((-1 : ℚ) ^ (n - j) * (Nat.factorial (j - 1) : ℚ) *
          (Nat.stirlingSecond n j : ℚ)) / (2 : ℚ) ^ (j - 1)))
        + (if n = 1 then (2 : ℚ) else 0) := by
  by_cases h0 : n = 0
  · subst h0
    simp
  by_cases h1 : n = 1
  · subst h1
    simp [Finset.sum_range_succ, Finset.Icc_self,
      Finset.sum_singleton, Nat.stirlingSecond_self]
    norm_num
  have hn : 1 ≤ n := by omega
  rw [ite_eq_right h1, add_zero, eq_neg_iff_add_eq_zero]
  simp_rw [Finset.mul_sum]
  rw [aux_swap, ← Finset.sum_add_distrib, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  -- At j = i + 1 the Stirling recurrence turns the two terms into a single difference.
  let F (i : ℕ) := (i.factorial : ℚ) / 2 ^ i * (-1 : ℚ) ^ (n - i) * Nat.stirlingSecond (n - 1) i
  calc
    _ = (n : ℚ) * 2 * ∑ i ∈ Finset.range n, (F (i + 1) - F i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_comm 1 i, Nat.add_sub_cancel]
      have hinner : (∑ k ∈ Finset.Icc (i + 1) n, (n.choose k : ℚ) *
            (k * ((-1 : ℚ) ^ (k - (i + 1)) * i.factorial * Nat.stirlingSecond k (i + 1) / 2 ^ i)))
          = (i.factorial : ℚ) / 2 ^ i *
            (n * (-1 : ℚ) ^ (n - (i + 1)) * Nat.stirlingSecond (n - 1) i) := by
        have h := aux_inner n (i + 1) hn (Nat.succ_pos _) hi'
        rw [Nat.add_sub_cancel] at h
        rw [← h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hinner, Nat.stirlingSecond_succ_right n i h0]
      dsimp [F]
      rw [Nat.factorial_succ, pow_succ (2 : ℚ) i, show n - i = n - (i + 1) + 1 by omega,
        pow_succ (-1 : ℚ) (n - (i + 1))]
      push_cast
      field_simp
      ring
    _ = 0 := by
      have hstart : Nat.stirlingSecond (n - 1) 0 = 0 := by
        rw [show n - 1 = (n - 2).succ by omega, Nat.stirlingSecond_succ_zero]
      rw [Finset.sum_range_sub]
      simp [F, hstart, Nat.stirlingSecond_eq_zero_of_lt (show n - 1 < n by omega)]

private def aux_H (n : ℕ) : ℚ :=
  (n : ℚ) * ∑ j ∈ Finset.Icc 1 n,
    (((-1 : ℚ) ^ (n - j) * (Nat.factorial (j - 1) : ℚ) *
      (Nat.stirlingSecond n j : ℚ)) / (2 : ℚ) ^ (j - 1))

private def aux_G (n : ℕ) : ℚ :=
  2 * (1 - (2 : ℚ) ^ n) * bernoulli n

private theorem aux_Hrel (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_H k) + aux_H n
    = (if n = 1 then (2 : ℚ) else 0) := by
  unfold aux_H
  have h := aux_Fconv n
  linarith

private theorem aux_bernoulli_half (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k
    = (2 - (2 : ℚ) ^ N) * bernoulli N := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  calc
    _ = (2 : ℝ) ^ N * bernoulliFun N 2⁻¹ := by
      simp only [bernoulliFun, Polynomial.bernoulli, Polynomial.map_sum, Polynomial.map_monomial,
        Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_mul, map_natCast, eq_ratCast,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_left_comm ((2 : ℝ) ^ N), inv_pow, ← pow_sub₀ _ two_ne_zero (Nat.sub_le N k),
        Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hk), mul_comm (bernoulli k : ℝ)]
      exact mul_right_comm _ _ _
    _ = _ := by rw [bernoulliFun_eval_half]; field_simp

private theorem aux_Grel (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_G k) + aux_G n
    = (if n = 1 then (2 : ℚ) else 0) := by
  unfold aux_G
  have hT := aux_bernoulli_half n
  have hS := sum_bernoulli n
  have e1 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (2 * (1 - (2 : ℚ) ^ k) * bernoulli k))
      = 2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k)
        - 2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have e2 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k)
      = (if n = 1 then (1 : ℚ) else 0) + bernoulli n := by
    rw [Finset.sum_range_succ, hS, Nat.choose_self, Nat.cast_one, one_mul]
  rw [e1, e2, hT]
  by_cases hn : n = 1
  · subst hn
    simp only [ite_true]
    ring
  · simp only [hn, ite_false]
    ring

private theorem aux_unique : ∀ n, aux_H n = aux_G n := by
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  have hHn := aux_Hrel n
  have hGn := aux_Grel n
  have eH : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_H k)
      = (∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_H k) + aux_H n := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have eG : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_G k)
      = (∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_G k) + aux_G n := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hsum : (∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_H k)
      = ∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_G k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ih k hk]
  rw [eH, hsum] at hHn
  rw [eG] at hGn
  linarith

/-- **Garabedian's formula for the Bernoulli numbers, including $n = 0$.** For every natural
number $n$,

$$2(1 - 2^n) B_n = n \sum_{k=1}^{n} \frac{(-1)^{n-k} (k-1)!\, S(n, k)}{2^{k-1}},$$

where $B_n$ is the $n$-th Bernoulli number, with $B_1 = -\frac{1}{2}$, and $S(n, k)$ is the
Stirling number of the second kind. At $n = 0$ both sides are $0$. -/
theorem garabedian_genocchi_formula_general (n : ℕ) :
    2 * (1 - (2 : ℚ) ^ n) * bernoulli n =
      n * ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℚ) ^ (n - k) * (Nat.factorial (k - 1) : ℚ) *
          Nat.stirlingSecond n k) / (2 : ℚ) ^ (k - 1) := by
  have h := aux_unique n
  unfold aux_H aux_G at h
  exact h.symm

set_option linter.unusedVariables false in
/-- **Garabedian's formula for the Bernoulli numbers.** For every natural number $n \ge 1$,

$$2(1 - 2^n) B_n = n \sum_{k=1}^{n} \frac{(-1)^{n-k} (k-1)!\, S(n, k)}{2^{k-1}},$$

where $B_n$ is the $n$-th Bernoulli number, with $B_1 = -\frac{1}{2}$, and $S(n, k)$ is the
Stirling number of the second kind.

The identity also holds for $n = 0$, where both sides are $0$.

Proves `Wanted` entry `garabedian_genocchi_formula`.

Source: Schehrazade Zerroukhat and Laala Khaldi, "A Note on Explicit Formulas
for Bernoulli and Genocchi Numbers," Journal of Integer Sequences 28 (2025),
Article 25.6.7, equation (g19), lines 188–191 of the official TeX,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Zerroukhat/zerrou3.tex>,
which displays `2(1-2^n)B_n = G_n = n ∑ ...` and notes Garabedian's formula
is equivalent to it; this module formalizes the outer (Bernoulli-to-sum)
equality. Original: H. L. Garabedian, "A new formula for the Bernoulli
numbers," Bull. Amer. Math. Soc. 46 (1940), 531–533.
-/
@[nolint unusedArguments]
theorem garabedian_genocchi_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * (1 - (2 : ℚ) ^ n) * bernoulli n =
      n * ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℚ) ^ (n - k) * (Nat.factorial (k - 1) : ℚ) *
          Nat.stirlingSecond n k) / (2 : ℚ) ^ (k - 1) := by
  exact garabedian_genocchi_formula_general n

end

end MetaMathlibExt
