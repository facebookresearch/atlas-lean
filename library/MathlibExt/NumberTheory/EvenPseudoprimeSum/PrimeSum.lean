/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# An explicit prime sum

For the denominator `p - 1`, separate off a correction bounded
by telescoping over all integers from two to the cutoff. Apply
`DuffinSchaeffer.sum_primesLE_log_div_le` to the remaining sum
with denominator `p`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

private theorem telescope (x : ℝ) (hx : 2 ≤ x) :
    log x / (x * (x - 1)) ≤ (5 / 2) * (1 / √(x - 1) - 1 / √x) := by
  have s : 0 < x := by linarith
  have h : 0 < x - 1 := by linarith
  have a : 0 < √x := Real.sqrt_pos.2 s
  have b : 0 < √(x - 1) := Real.sqrt_pos.2 h
  have ea := Real.sq_sqrt s.le
  have eb := Real.sq_sqrt h.le
  have l : log x ≤ √x := by
    have t := Real.log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
    rw [log_div a.ne' (by norm_num : (2 : ℝ) ≠ 0), log_sqrt s.le] at t
    linarith [Real.log_two_lt_d9]
  have c : √x ≤ (3 / 2) * √(x - 1) := by nlinarith
  have z : (√x - √(x - 1)) * (√x + √(x - 1)) = 1 := by nlinarith
  calc
    _ ≤ √x / (x * (x - 1)) := by gcongr
    _ = 1 / (√x * (x - 1)) := by field_simp; nlinarith
    _ = (1 + √x / √(x - 1)) * (1 / √(x - 1) - 1 / √x) := by
      field_simp
      nlinarith [congrArg (fun w : ℝ => w * (x - 1)) z]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · have : √x / √(x - 1) ≤ 3 / 2 := by rwa [div_le_iff₀ b]
        linarith
      apply sub_nonneg.mpr
      gcongr
      linarith

private theorem correction {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ n.primesLE, log p / ((p : ℝ) * (p - 1))) ≤ 5 / 2 := by
  have hsub : n.primesLE ⊆ Icc 2 n := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, (Nat.mem_primesLE.mp hp).1⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
  · intro i hi _
    have h : (2 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    exact div_nonneg (log_natCast_nonneg _)
      (mul_nonneg (by positivity) (by linarith))
  let f := fun i : ℕ => -(1 / √((i : ℝ) - 1))
  calc
    _ ≤ ∑ i ∈ Icc 2 n, (5 / 2 : ℝ) * (f (i + 1) - f i) := by
      apply sum_le_sum
      intro i hi
      have h : (2 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      simpa [f, sub_eq_add_neg, add_comm] using telescope i h
    _ ≤ 5 / 2 := by
      rw [← mul_sum, sum_Icc_sub hn, show f 2 = -1 by norm_num [f]]
      have he : f (n + 1) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith

/-- For an integer cutoff at least two, the sum of `log p / (p - 1)`
over primes up to the cutoff is at most its logarithm plus four.
Use `DuffinSchaeffer.sum_primesLE_log_div_le` and a correction. -/
theorem prime_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ n.primesLE, log p / ((p : ℝ) - 1)) ≤ log n + 4 := by
  have h := DuffinSchaeffer.sum_primesLE_log_div_le (N := n) (by omega)
  have h₄ : log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  calc
    _ = (∑ p ∈ n.primesLE, log p / (p : ℝ)) +
        ∑ p ∈ n.primesLE, log p / ((p : ℝ) * (p - 1)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have h₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      have h₂ : (0 : ℝ) < p - 1 := by linarith
      have h₃ : (0 : ℝ) < p := by linarith
      field_simp
      ring
    _ ≤ _ := by linarith only [h, correction hn, h₄]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
