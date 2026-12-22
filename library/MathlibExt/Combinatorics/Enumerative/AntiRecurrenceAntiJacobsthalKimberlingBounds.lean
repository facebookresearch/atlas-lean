/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AntiRecurrenceGaps
import Mathlib.Tactic.NormNum

/-!
# Kimberling's bounds for the anti-Jacobsthal numbers

`antiJacobsthal_kimberling_bounds` bounds the anti-recurrence numbers for `[2, 1]` and both
subsequences of its complement. The proof uses consecutive complement values between the
first two values in each interval of length seven and excludes equality between an
anti-recurrence number and a later complement value.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 2.
-/

namespace MetaMathlibExt

private def first (r : ℕ) : ℕ := antiTribonacciMex (antiRecurrenceState [2, 1] r).2
private def second (r : ℕ) : ℕ :=
  antiTribonacciMex (insert (first r) (antiRecurrenceState [2, 1] r).2)

private theorem block_values (r : ℕ) :
    antiRecurrence [2, 1] (r + 1) = 2 * first r + second r ∧
      antiRecurrenceComplement [2, 1] (2 * r + 1) = first r ∧
      antiRecurrenceComplement [2, 1] (2 * r + 2) = second r := by
  have h₁ : (2 * r + 1 - 1) / 2 = r := by omega
  have h₂ : (2 * r + 1 - 1) % 2 = 0 := by omega
  have h₃ : (2 * r + 2 - 1) / 2 = r := by omega
  have h₄ : (2 * r + 2 - 1) % 2 = 1 := by omega
  constructor
  · simp [antiRecurrence, antiRecurrenceState, antiRecurrenceBlock, first, second]
  · constructor
    · change (antiRecurrenceState [2, 1] ((2 * r + 1 - 1) / 2 + 1)).1.getD
        ((2 * r + 1 - 1) % 2) 0 = first r
      rw [h₁, h₂]
      rfl
    · change (antiRecurrenceState [2, 1] ((2 * r + 2 - 1) / 2 + 1)).1.getD
        ((2 * r + 2 - 1) % 2) 0 = second r
      rw [h₃, h₄]
      rfl

private theorem pair_order (r : ℕ) : first r < second r ∧ second r < first (r + 1) := by
  let s := (antiRecurrenceState [2, 1] r).2
  have hstate : (antiRecurrenceState [2, 1] (r + 1)).2 =
      insert (2 * first r + second r) (insert (second r) (insert (first r) s)) := by
    simp [antiRecurrenceState, antiRecurrenceBlock, s, first, second,
      Finset.insert_comm]
  have hy := antiTribonacciMex_notMem (insert (first r) s)
  have hz := antiTribonacciMex_notMem (antiRecurrenceState [2, 1] (r + 1)).2
  change second r ∉ insert (first r) s at hy
  change first (r + 1) ∉ (antiRecurrenceState [2, 1] (r + 1)).2 at hz
  rw [hstate] at hz
  have hxy : first r ≤ second r :=
    antiTribonacciMex_le_of_notMem s (antiTribonacciMex_pos _) fun h =>
      hy (Finset.mem_insert_of_mem h)
  have hyz : second r ≤ first (r + 1) :=
    antiTribonacciMex_le_of_notMem (insert (first r) s) (antiTribonacciMex_pos _)
      fun h => hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  simp only [Finset.mem_insert, not_or] at hy hz
  omega

private theorem sum_mem_state (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    antiRecurrence [2, 1] n ∈ (antiRecurrenceState [2, 1] m).2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : n = m + 1
    · subst n
      exact Finset.mem_insert_self _ _
    · have h := ih (by omega)
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

private theorem anchors (q : ℕ) : first (3 * q) = 7 * q + 1 ∧
    second (3 * q) = 7 * q + 2 := by
  have h := (antiRecurrence_mem_Icc_of_bounded [2, 1]
    (by simp) (by simp) (by decide) (n := q + 1) (by omega)).2
  have h₁ := h 0 (by decide)
  have h₂ := h 1 (by decide)
  norm_num at h₁ h₂
  have hv := block_values (3 * q)
  have he₁ : antiRecurrenceComplement [2, 1] (2 * (3 * q) + 1) = 7 * q + 1 := by
    convert h₁ using 1
    congr 1
    omega
  have he₂ : antiRecurrenceComplement [2, 1] (2 * (3 * q) + 2) = 7 * q + 2 := by
    convert h₂ using 1
    congr 1
    omega
  omega

private theorem cluster (q : ℕ) :
    (first (3 * q) = 7 * q + 1 ∧ second (3 * q) = 7 * q + 2) ∧
    (7 * q + 3 ≤ first (3 * q + 1) ∧ first (3 * q + 1) ≤ 7 * q + 4) ∧
    (7 * q + 4 ≤ second (3 * q + 1) ∧ second (3 * q + 1) ≤ 7 * q + 5) ∧
    (7 * q + 5 ≤ first (3 * q + 2) ∧ first (3 * q + 2) ≤ 7 * q + 6) ∧
    second (3 * q + 2) = 7 * q + 7 := by
  have h₀ := anchors q
  have h₃ := anchors (q + 1)
  have hp₀ := pair_order (3 * q)
  have hp₁ := pair_order (3 * q + 1)
  have hp₂ := pair_order (3 * q + 2)
  rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega] at hp₁
  have he : 3 * (q + 1) = 3 * q + 2 + 1 := by omega
  rw [he] at h₃
  have hlast : second (3 * q + 2) = 7 * q + 7 := by
    by_contra hne
    have hvalues : first (3 * q + 2) = 7 * q + 5 ∧
        second (3 * q + 2) = 7 * q + 6 := by omega
    have hsum := (block_values (3 * q + 2)).1
    have hanchor := (anchors (3 * q + 2)).2
    have hmem := sum_mem_state (3 * q + 2 + 1) (3 * (3 * q + 2)) (by omega) (by omega)
    have hnot := antiTribonacciMex_notMem
      (insert (first (3 * (3 * q + 2)))
        (antiRecurrenceState [2, 1] (3 * (3 * q + 2))).2)
    change second (3 * (3 * q + 2)) ∉ _ at hnot
    have heq : second (3 * (3 * q + 2)) = antiRecurrence [2, 1] (3 * q + 2 + 1) := by
      omega
    exact hnot (heq ▸ Finset.mem_insert_of_mem hmem)
  exact ⟨h₀, by omega, by omega, by omega, hlast⟩

/-- **Kimberling's bounds for the anti-Jacobsthal numbers.** Let $A_n$ be the anti-recurrence
numbers of the linear form $a = (2, 1)$ (the anti-Jacobsthal numbers), let $B_m$ be its
non-anti-recurrence numbers, and put $B^1_n = B_{2n-1}$ and $B^2_n = B_{2n}$. Then for every
$n \ge 1$ we have $0 \le A_n - 7n + 4 \le 3$, $0 \le 3B^1_n - 7n + 6 \le 4$ and
$0 \le 3B^2_n - 7n + 2 \le 3$.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 2 (`integers-2026-A24-thm-2`). -/
public theorem antiJacobsthal_kimberling_bounds {n : ℕ} (hn : 1 ≤ n) :
    (0 ≤ (antiRecurrence [2, 1] n : ℤ) - 7 * n + 4 ∧
        (antiRecurrence [2, 1] n : ℤ) - 7 * n + 4 ≤ 3) ∧
      (0 ≤ 3 * (antiRecurrenceComplement [2, 1] (2 * n - 1) : ℤ) - 7 * n + 6 ∧
        3 * (antiRecurrenceComplement [2, 1] (2 * n - 1) : ℤ) - 7 * n + 6 ≤ 4) ∧
      (0 ≤ 3 * (antiRecurrenceComplement [2, 1] (2 * n) : ℤ) - 7 * n + 2 ∧
        3 * (antiRecurrenceComplement [2, 1] (2 * n) : ℤ) - 7 * n + 2 ≤ 3)
    := by
  let q := (n - 1) / 3
  have hr := Nat.mod_lt (n - 1) (by decide : 0 < 3)
  have hdiv := Nat.div_add_mod (n - 1) 3
  have hc := cluster q
  have hcases : n = 3 * q + 1 ∨ n = 3 * q + 2 ∨ n = 3 * q + 3 := by
    dsimp [q]
    omega
  rcases hcases with h | h | h
  · have hv := block_values (3 * q)
    have hi₁ : 2 * (3 * q + 1) - 1 = 2 * (3 * q) + 1 := by omega
    have hi₂ : 2 * (3 * q + 1) = 2 * (3 * q) + 2 := by omega
    rw [h, hi₁, hi₂, hv.1, hv.2.1, hv.2.2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · have hv := block_values (3 * q + 1)
    have hi₁ : 2 * (3 * q + 2) - 1 = 2 * (3 * q + 1) + 1 := by omega
    have hi₂ : 2 * (3 * q + 2) = 2 * (3 * q + 1) + 2 := by omega
    rw [h, show 3 * q + 2 = 3 * q + 1 + 1 by omega, hi₁, hi₂,
      hv.1, hv.2.1, hv.2.2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · have hv := block_values (3 * q + 2)
    have hi₁ : 2 * (3 * q + 3) - 1 = 2 * (3 * q + 2) + 1 := by omega
    have hi₂ : 2 * (3 * q + 3) = 2 * (3 * q + 2) + 2 := by omega
    rw [h, show 3 * q + 3 = 3 * q + 2 + 1 by omega, hi₁, hi₂,
      hv.1, hv.2.1, hv.2.2]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega

end MetaMathlibExt
