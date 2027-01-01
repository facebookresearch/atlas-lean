/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# A progression whose affine image consists of powers
-/

open Finset Polynomial

namespace MathlibExt.Combinatorics.Additive.PowerSums

@[expose] public noncomputable section

/-- The coefficient used for exponents `j` from 2 through `k` in the progression. -/
def factor (k D j : ℕ) := k.choose j * k ^ (j - 2) * D ^ (j - 1)

/-- The progression obtained by dividing `(1 + k D n)^k - 1` by `k² D` when `k ≥ 2`,
`D > 0`. The coefficient formula defines it for all natural parameters. -/
def prog (k D n : ℕ) : ℕ := n + ∑ j ∈ Icc 2 k, factor k D j * n ^ j

/-- The coefficient of degree `k` in the progression for `k ≥ 2`. -/
def top (k D : ℕ) := k ^ (k - 2) * D ^ (k - 1)

/-- The difference of consecutive values of the progression. -/
def step (k D n : ℕ) := prog k D (n + 1) - prog k D n

/-- The nonlinear part with one factor of `D` removed from every term. -/
def auxPoly (k D : ℕ) : ℕ[X] := ∑ j ∈ Icc 2 k, C (k.choose j * k ^ (j - 2) * D ^ (j - 2)) * X ^ j

/-- The progression as a polynomial with natural coefficients. -/
def poly (k D : ℕ) : ℕ[X] := X + C D * auxPoly k D

variable {k D N : ℕ}

/-- Evaluating the polynomial at any natural argument gives the progression value. -/
theorem eval_poly (k D n : ℕ) : (poly k D).eval n = prog k D n := by
  simp only [poly, auxPoly, eval_add, eval_mul, eval_X, eval_C, eval_finsetSum, eval_pow,
    prog, mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  unfold factor
  rw [show j - 1 = j - 2 + 1 by omega, pow_succ]
  ring

/-- For `k ≥ 2` the affine rescaling of the progression at `n` is `(1 + k D n)^k`. -/
theorem rescale (hk : 2 ≤ k) (D n : ℕ) : 1 + k ^ 2 * D * prog k D n = (1 + k * D * n) ^ k := by
  rw [add_comm (1 : ℕ) (k * D * n), add_pow, ← sum_range_add_sum_Ico _
    (show 2 ≤ k + 1 by omega), show Ico 2 (k + 1) = Icc 2 k by ext; simp]
  simp only [Nat.cast_id, one_pow, mul_one, prog, mul_add, mul_sum]
  have h : (∑ i ∈ range 2, (k * D * n) ^ i * k.choose i) = 1 + k ^ 2 * D * n := by
    simp [sum_range_succ, Nat.choose_one_right]; ring
  rw [h, ← add_assoc]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  unfold factor
  rw [mul_pow, mul_pow, show j - 1 = j - 2 + 1 by omega, pow_succ]
  have h₁ : k ^ j = k ^ (j - 2) * k ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hj']
  have h₂ : D ^ j = D ^ (j - 2) * D ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [h₁, h₂]; ring

/-- For `k ≥ 2` the polynomial has degree at most `k` and coefficient `top k D` at `k`. -/
theorem prog_poly (hk : 2 ≤ k) (D : ℕ) :
    (poly k D).natDegree ≤ k ∧ (poly k D).coeff k = top k D := by
  have eq : poly k D = X + ∑ j ∈ Icc 2 k, C (factor k D j) * X ^ j := by
    unfold poly auxPoly
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_Icc.mp hj).1
    unfold factor
    rw [← mul_assoc, ← C_mul, show j - 1 = j - 2 + 1 by omega, pow_succ]
    congr 2; ring
  rw [eq]
  constructor
  · refine natDegree_add_le_of_degree_le ?_ ?_
    · simpa using (by omega : 1 ≤ k)
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le ..).trans (by simpa using (mem_Icc.mp hj).2)
  · rw [coeff_add, finsetSum_coeff]
    simp only [coeff_X, show (1 : ℕ) ≠ k by omega, ite_false, zero_add, coeff_C_mul, coeff_X_pow]
    simp [hk, factor, top]

/-- The progression starts at zero. -/
theorem prog_zero (k D : ℕ) : prog k D 0 = 0 := by
  rw [prog, zero_add]
  exact sum_eq_zero fun j hj => by rw [zero_pow (by have := (mem_Icc.mp hj).1; omega), mul_zero]

/-- The progression is strictly increasing in its natural argument. -/
theorem prog_inc (k D : ℕ) : StrictMono (prog k D) := by
  intro x y h
  exact add_lt_add_of_lt_of_le h (sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))

/-- For `k ≥ 2` and `N > 0` the progression is at most its value at one times `N^k`. -/
theorem prog_le (hk : 2 ≤ k) (D : ℕ) (hN : 0 < N) : prog k D N ≤ prog k D 1 * N ^ k := by
  unfold prog
  rw [add_mul, sum_mul, one_mul]
  refine Nat.add_le_add ?_ (sum_le_sum fun j hj => ?_)
  · exact Nat.le_self_pow (by omega) N
  · rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (mem_Icc.mp hj).2)

/-- `geom_sum₂_mul_of_le` for consecutive natural numbers. -/
private theorem delta_formula (n d : ℕ) : (n + 1) ^ d - n ^ d =
    ∑ j ∈ range d, n ^ j * (n + 1) ^ (d - 1 - j) := by
  simpa using (geom_sum₂_mul_of_le (Nat.le_succ n) d).symm

private theorem step_repr (k D n : ℕ) : step k D n =
    1 + ∑ j ∈ Icc 2 k, factor k D j * ((n + 1) ^ j - n ^ j) := by
  have he : prog k D (n + 1) = prog k D n +
      (1 + ∑ j ∈ Icc 2 k, factor k D j * ((n + 1) ^ j - n ^ j)) := by
    rw [prog, prog, add_add_add_comm n, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by
      rw [← mul_add, Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ _) _)]
  rw [step, he, Nat.add_sub_cancel_left]

/-- Successive differences of the progression are nondecreasing. -/
theorem step_mono (k D : ℕ) : Monotone (step k D) := by
  intro n m h
  rw [step_repr, step_repr]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j hj
  apply Nat.mul_le_mul_left
  rw [delta_formula, delta_formula]
  exact sum_le_sum fun i _ => Nat.mul_le_mul (Nat.pow_le_pow_left h _)
    (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

/-- For `k ≥ 2`, the last step times the number of steps is at most `k` times
the final progression value. -/
theorem step_bound (hk : 2 ≤ k) (D n : ℕ) : (n + 1) * step k D n ≤ k * prog k D (n + 1) := by
  rw [step_repr, prog, mul_add, mul_add k, mul_one, mul_sum, mul_sum]
  apply Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
  apply sum_le_sum
  intro j hj
  obtain ⟨hj, hjk⟩ := mem_Icc.mp hj
  have hsub : (n + 1) ^ j - n ^ j ≤ j * (n + 1) ^ (j - 1) := by
    rw [delta_formula, ← show (∑ i ∈ range j, (n + 1) ^ i * (n + 1) ^ (j - 1 - i)) =
      j * (n + 1) ^ (j - 1) from by simpa using geom_sum₂_self (n + 1) j]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
  calc
    _ ≤ (n + 1) * (factor k D j * (k * (n + 1) ^ (j - 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hsub.trans (Nat.mul_le_mul_right _ hjk)))
    _ = _ := by
      rw [show (n + 1) ^ j = (n + 1) ^ (j - 1) * (n + 1) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]]
      ring

end

end MathlibExt.Combinatorics.Additive.PowerSums
