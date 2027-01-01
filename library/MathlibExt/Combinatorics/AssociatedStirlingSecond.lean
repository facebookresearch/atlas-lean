/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Two-associated Stirling numbers of the second kind

This file defines the two-associated Stirling numbers of the second kind and proves their
recurrence and support bound.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **2-associated Stirling numbers of the second kind.** For natural numbers $n$ and $k$, the
2-associated Stirling number of the second kind is the integer
$S_2(n, k) = \sum_{j=0}^{k} (-1)^j \binom{n}{j} S(n - j, k - j)$, where $S$ denotes the
Stirling numbers of the second kind.

By inclusion and exclusion over singleton blocks, $S_2(n, k)$ is the number of partitions of an
$n$-element set into $k$ blocks, each containing at least two elements. -/
def twoAssocStirlingSecond (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j) * (Nat.choose n j : ℤ) *
      (Nat.stirlingSecond (n - j) (k - j) : ℤ)

private lemma twoAssoc_eq_zero_of_lt (n k : ℕ) (h : n < k) :
    twoAssocStirlingSecond n k = 0 := by
  simp only [twoAssocStirlingSecond]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_range] at hu
  by_cases hnu : n < u
  · have hC : Nat.choose n u = 0 :=
      Nat.choose_eq_zero_of_lt hnu
    simp [hC]
  · push Not at hnu
    have hS : Nat.stirlingSecond (n - u) (k - u) = 0 := by
      apply Nat.stirlingSecond_eq_zero_of_lt
      omega
    simp [hS]

private lemma twoAssoc_self (n : ℕ) (hn : n ≠ 0) :
    twoAssocStirlingSecond n n = 0 := by
  simpa only [twoAssocStirlingSecond, Nat.stirlingSecond_self,
    Nat.cast_one, mul_one] using
    Int.alternating_sum_range_choose_of_ne hn

/-- **Recurrence for 2-associated Stirling numbers of the second kind.** Write $S_2(n, k)$ for
the 2-associated Stirling number of the second kind. For natural numbers $m$ and $k$ with
$1 \le k \le m$, we have $S_2(m + 2, k) = k \, S_2(m + 1, k) + (m + 1) \, S_2(m, k - 1)$. -/
theorem twoAssocStirlingSecond_recurrence (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    twoAssocStirlingSecond (m + 2) k =
      (k : ℤ) * twoAssocStirlingSecond (m + 1) k +
        (m + 1 : ℤ) * twoAssocStirlingSecond m (k - 1) := by
  let coeff (u : ℕ) : ℤ := (-1) ^ u * (Nat.choose (m + 1) u : ℤ)
  let b (u : ℕ) : ℤ := coeff u * (Nat.stirlingSecond (m + 2 - u) (k - u) : ℤ)
  let c (u : ℕ) : ℤ := coeff u * (Nat.stirlingSecond (m + 1 - u) (k - 1 - u) : ℤ)
  let w (u : ℕ) : ℤ := coeff u * u * (Nat.stirlingSecond (m + 1 - u) (k - u) : ℤ)
  have hshift (v : ℕ) : k - (v + 1) = k - 1 - v := by omega
  -- The shifted part of Pascal's identity changes sign in the alternating sum.
  have hpascal : twoAssocStirlingSecond (m + 2) k =
      (∑ u ∈ Finset.range (k + 1), b u) - twoAssocStirlingSecond (m + 1) (k - 1) := by
    unfold twoAssocStirlingSecond
    rw [Nat.sub_add_cancel hk, Finset.sum_range_succ', Finset.sum_range_succ' b,
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_) ?_
    · dsimp only [b, coeff]
      rw [Nat.choose_succ_succ' (m + 1) v, Nat.cast_add, Nat.add_sub_add_right (m + 1) 1 v,
        hshift, pow_succ]
      ring
    · simp [b, coeff]
  -- Absorb the weight u into the binomial coefficient and shift once more.
  have hw : (∑ u ∈ Finset.range (k + 1), w u) =
      -(m + 1 : ℤ) * twoAssocStirlingSecond m (k - 1) := by
    rw [Finset.sum_range_succ', show w 0 = 0 by simp [w], add_zero, twoAssocStirlingSecond,
      Nat.sub_add_cancel hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [w, coeff]
    rw [mul_assoc ((-1 : ℤ) ^ (v + 1)), ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq,
      Nat.add_sub_add_right, hshift, pow_succ]
    push_cast
    ring
  have hlast : Nat.stirlingSecond (m + 1 - k) 0 = 0 := by
    rw [Nat.succ_sub hkm, Nat.stirlingSecond_succ_zero]
  have hkk : k - 1 - k = 0 := Nat.sub_eq_zero_of_le (Nat.sub_le k 1)
  have hdrop : (∑ u ∈ Finset.range (k + 1), c u) = twoAssocStirlingSecond (m + 1) (k - 1) := by
    rw [Finset.sum_range_succ, show c k = 0 by simp [c, hkk, hlast], add_zero,
      twoAssocStirlingSecond, Nat.sub_add_cancel hk]
  -- The ordinary Stirling recurrence contributes k - u and the cancelling sum of c.
  have hdecomp : (∑ u ∈ Finset.range (k + 1), b u) =
      (k : ℤ) * twoAssocStirlingSecond (m + 1) k - (∑ u ∈ Finset.range (k + 1), w u) +
        ∑ u ∈ Finset.range (k + 1), c u := by
    rw [twoAssocStirlingSecond, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huk := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hs : Nat.stirlingSecond (m + 2 - u) (k - u) =
        (k - u) * Nat.stirlingSecond (m + 1 - u) (k - u) +
          Nat.stirlingSecond (m + 1 - u) (k - 1 - u) := by
      rw [Nat.succ_sub (by omega : u ≤ m + 1)]
      by_cases he : u = k
      · subst u
        simp [hkk, hlast]
      · rw [Nat.stirlingSecond_succ_left _ _ (by omega), Nat.sub_right_comm]
    dsimp only [b, c, w, coeff]
    rw [hs, Nat.cast_add, Nat.cast_mul, Nat.cast_sub huk]
    ring
  rw [hpascal, hdecomp, hw, hdrop]
  ring

private lemma twoAssoc_near_diagonal (m : ℕ) (hm : 0 < m) :
    twoAssocStirlingSecond (m + 2) (m + 1) = 0 := by
  rw [twoAssocStirlingSecond, Finset.sum_range_succ]
  have hlast : Nat.stirlingSecond (m + 2 - (m + 1)) (m + 1 - (m + 1)) = 0 := by
    norm_num [Nat.stirlingSecond_succ_zero]
  rw [hlast, Nat.cast_zero, mul_zero, add_zero]
  calc
    (∑ u ∈ Finset.range (m + 1), (-1 : ℤ) ^ u * (Nat.choose (m + 2) u : ℤ) *
        (Nat.stirlingSecond (m + 2 - u) (m + 1 - u) : ℤ)) =
      (Nat.choose (m + 2) 2 : ℤ) *
        ∑ u ∈ Finset.range (m + 1), (-1 : ℤ) ^ u * (Nat.choose m u : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hum := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
      have hp := Nat.choose_mul (n := m + 2) hum
      rw [Nat.choose_symm_add,
        Nat.choose_symm_of_eq_add (show m + 2 - u = m - u + 2 by omega)] at hp
      have hfirst : m + 2 - u = (m + 1 - u) + 1 := by omega
      rw [hfirst, Nat.stirlingSecond_succ_self_left, ← hfirst, mul_assoc, ← Nat.cast_mul,
        ← hp, Nat.cast_mul, mul_left_comm]
    _ = 0 := by
      rw [Int.alternating_sum_range_choose_of_ne (Nat.ne_of_gt hm), mul_zero]

/-- **Vanishing of 2-associated Stirling numbers of the second kind.** For natural numbers
$n$ and $k$ with $n < 2k$, the 2-associated Stirling number of the second kind $S_2(n, k)$
equals $0$. -/
theorem twoAssocStirlingSecond_eq_zero_of_lt_two_mul (n k : ℕ) (hnk : n < 2 * k) :
    twoAssocStirlingSecond n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
      have hk : 1 ≤ k := by omega
      by_cases hnk' : n < k
      · exact twoAssoc_eq_zero_of_lt n k hnk'
      push Not at hnk'
      by_cases heq : k = n
      · subst k
        exact twoAssoc_self n (by omega)
      have hkn : k < n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      by_cases hnear : k = m + 1
      · subst k
        exact twoAssoc_near_diagonal m (by omega)
      have hkm : k ≤ m := by omega
      rw [twoAssocStirlingSecond_recurrence m k hk hkm,
        ih (m + 1) (by omega) k (by omega),
        ih m (by omega) (k - 1) (by omega)]
      ring

end MetaMathlibExt
