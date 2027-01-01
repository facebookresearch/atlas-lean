/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

section

namespace MetaMathlibExt

private theorem vander_single (a b t : ℕ) :
    Nat.choose (a + b) t =
      ∑ i ∈ Finset.range (t + 1), Nat.choose a i * Nat.choose b (t - i) := by
  rw [Nat.add_choose_eq a b t]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Nat.choose a i * Nat.choose b j) t

private theorem inner_sum (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k) ^ 2 * (Nat.choose k j * Nat.choose k (n - j)) =
      (Nat.choose n j) ^ 3 := by
  have hmul : ∀ i ≤ n, ∀ s ≤ n, Nat.choose n (n - i) * Nat.choose (n - i) s =
      Nat.choose n s * Nat.choose (n - s) i := by
    intro i hi s hs
    rcases le_or_gt s (n - i) with h | h
    · rw [Nat.choose_mul h, Nat.choose_symm_of_eq_add (show n - s = n - i - s + i by omega)]
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n - s < i by omega),
        mul_zero, mul_zero]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (Nat.choose n (n + 1 - 1 - i)) ^ 2 *
          (Nat.choose (n + 1 - 1 - i) j * Nat.choose (n + 1 - 1 - i) (n - j)) =
        (Nat.choose n j) ^ 2 * (Nat.choose j i * Nat.choose (n - j) i) := by
    intro i hi
    have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
    rw [Nat.add_sub_cancel, pow_two, mul_mul_mul_comm, hmul i hin j hj,
      hmul i hin (n - j) (Nat.sub_le n j), Nat.sub_sub_self hj, Nat.choose_symm hj]
    ring
  have hV : ∑ i ∈ Finset.range (n + 1), Nat.choose j i * Nat.choose (n - j) i =
      Nat.choose n j := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) fun i _ hi => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi), zero_mul]]
    conv_rhs => rw [← Nat.sub_add_cancel hj, vander_single (n - j) j j]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hi), mul_comm]
  rw [← Finset.sum_range_reflect, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hV, ← pow_succ]

/-- **Strehl's identity for the Franel numbers.** For every natural number $n$,

$$\sum_{k=0}^{n} \binom{n}{k}^2 \binom{2k}{n} = \sum_{k=0}^{n} \binom{n}{k}^3,$$

where the right-hand side is the $n$-th Franel number.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of
Integer Sequences 29 (2026), Article 26.1.8, equation `1est`, lines 110–114,
<https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.tex>, recalling
V. Strehl, *Binomial identities — combinatorial and algorithmic aspects*,
Discrete Math. 136 (1994), formula (29).

Proves `Wanted` entry `strehl_franel_binomial_identity`.
-/
theorem strehl_franel_binomial_identity (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Nat.choose (2 * k) n) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 3 := by
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      (Nat.choose n k) ^ 2 * Nat.choose (2 * k) n =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n k) ^ 2 * (Nat.choose k j * Nat.choose k (n - j)) := by
    intro k _
    rw [two_mul k, vander_single k k n, Finset.mul_sum]
  have hLHS : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Nat.choose (2 * k) n) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n k) ^ 2 * (Nat.choose k j * Nat.choose k (n - j)) :=
    Finset.sum_congr rfl hexpand
  rw [hLHS, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  exact inner_sum n j (by omega)

end MetaMathlibExt

end
