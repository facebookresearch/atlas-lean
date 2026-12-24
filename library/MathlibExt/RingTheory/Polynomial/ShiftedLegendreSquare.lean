/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A square identity for the shifted Legendre polynomials

Put `w = X(1 - X)` and `θ = w d/dX`. The equation `θ² P = -n(n+1) w P` for the
shifted Legendre polynomial gives a third-order equation for its square. In powers
of `w` the latter equation telescopes; in powers of `X` it gives uniqueness.
-/

namespace Polynomial

open Finset

noncomputable section

namespace LegendreSquare

private def w : ℤ[X] := X * (1 - X)

private def θ (f : ℤ[X]) := w * derivative f

private def op (a : ℤ) (f : ℤ[X]) := θ (θ (θ f)) + C (2 * a) * (θ (w * f) + w * θ f)

private lemma coeff_θ (f : ℤ[X]) (k : ℕ) :
    (θ f).coeff (k + 1) = f.coeff (k + 1) * (k + 1 : ℤ) - f.coeff k * k := by
  rw [θ, w, mul_assoc, coeff_X_mul, sub_mul, one_mul, coeff_sub, coeff_derivative]
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private lemma θ_zero (f : ℤ[X]) : (θ f).coeff 0 = 0 := by
  rw [θ, w, mul_assoc, coeff_X_mul_zero]

-- Once all coefficients through `k` vanish, only `θ³` contributes at `k+1`,
-- and there it multiplies the next coefficient by `(k+1)³`.
private lemma op_unique {a : ℤ} {f : ℤ[X]} (hf : op a f = 0) (h0 : f.coeff 0 = 0) : f = 0 := by
  have hw (g : ℤ[X]) (k : ℕ) (hg : ∀ i ≤ k, g.coeff i = 0) :
      (w * g).coeff (k + 1) = 0 := by
    rw [w, mul_assoc, coeff_X_mul, sub_mul, one_mul, coeff_sub, hg k le_rfl]
    cases k with
    | zero => rw [coeff_X_mul_zero, sub_zero]
    | succ k => rw [coeff_X_mul, hg k (by omega), sub_zero]
  have ht (g : ℤ[X]) (k : ℕ) (hg : ∀ i ≤ k, g.coeff i = 0) :
      ∀ i ≤ k, (θ g).coeff i = 0 := by
    rintro (_ | i) hi
    · exact θ_zero g
    · rw [coeff_θ, hg _ hi, hg i (by omega)]; ring
  ext k
  rw [coeff_zero]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0
    | succ k =>
      have hz : ∀ i ≤ k, f.coeff i = 0 := fun i hi => ih i (by omega)
      have hwf : (w * f).coeff k = 0 := by
        cases k with
        | zero => rw [w, mul_assoc, coeff_X_mul_zero]
        | succ k => exact hw f k fun i hi => hz i (by omega)
      have he := congrArg (fun g : ℤ[X] => g.coeff (k + 1)) hf
      simp only [op, coeff_add, coeff_zero, coeff_C_mul, coeff_θ, hz k le_rfl, ht f k hz k le_rfl,
        ht _ k (ht f k hz) k le_rfl, hwf, hw f k hz, hw _ k (ht f k hz)] at he
      apply mul_right_cancel₀ (by positivity : (k + 1 : ℤ) ^ 3 ≠ 0)
      linear_combination he

private lemma coeff_step (n k : ℕ) :
    (shiftedLegendre n).coeff (k + 1) * (k + 1 : ℤ) ^ 2 =
      (shiftedLegendre n).coeff k * ((k : ℤ) * (k + 1) - n * (n + 1 : ℤ)) := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre]
  by_cases hk : k ≤ n
  · have h₁ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (n + k) n)
    rw [show n + k + 1 - n = k + 1 by omega] at h₂
    rw [← add_assoc n k 1, pow_succ]
    push_cast [hk] at h₁ h₂
    calc
      _ = -(-1 : ℤ) ^ k * (n.choose (k + 1) * (k + 1 : ℤ)) *
          (((n + k + 1).choose n : ℤ) * (k + 1)) := by ring
      _ = _ := by rw [h₁, ← h₂]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]

private lemma legendre_eq (n : ℕ) :
    derivative (θ (shiftedLegendre n)) = -C ((n : ℤ) * (n + 1)) * shiftedLegendre n := by
  ext k
  rw [coeff_derivative, coeff_θ, neg_mul, coeff_neg, coeff_C_mul]
  linear_combination coeff_step n k

private lemma θ_mul (f g : ℤ[X]) : θ (f * g) = θ f * g + f * θ g := by
  simp only [θ, derivative_mul]; ring

private lemma op_sq (n : ℕ) : op ((n : ℤ) * (n + 1)) (shiftedLegendre n ^ 2) = 0 := by
  let f := shiftedLegendre n
  let a := C ((n : ℤ) * (n + 1))
  have h : θ (θ f) = -a * w * f := by rw [θ, legendre_eq]; simp only [a, f]; ring
  rw [op, map_mul C 2, map_ofNat]
  change θ (θ (θ (f ^ 2))) + 2 * a * (θ (w * f ^ 2) + w * θ (f ^ 2)) = 0
  have ha : θ a = 0 := by simp [θ, a]
  have h₂ : θ (θ (f ^ 2)) = 2 * θ f ^ 2 - 2 * a * (w * f ^ 2) := by
    rw [sq f]; simp only [θ_mul, show ∀ x y, θ (x + y) = θ x + θ y from
      fun x y => by simp [θ, mul_add], h]; ring
  have h₃ : θ (θ f ^ 2) = -2 * a * w * f * θ f := by rw [sq, θ_mul, h]; ring
  have hs : θ (f ^ 2) = 2 * f * θ f := by rw [sq, θ_mul]; ring
  have hd : ∀ x y, θ (x - y) = θ x - θ y := fun x y => by simp [θ, mul_sub]
  rw [h₂, hd, θ_mul, h₃, θ_mul (2 * a), θ_mul 2 a, ha, show θ 2 = 0 by simp [θ], hs]
  ring

private lemma θ_C_mul (c : ℤ) (f : ℤ[X]) : θ (C c * f) = C c * θ f := by
  rw [θ_mul, show θ (C c) = 0 by simp [θ], zero_mul, zero_add]

private lemma θ_pow (k : ℕ) : θ (w ^ k) = C (k : ℤ) * derivative w * w ^ k := by
  cases k with
  | zero => simp [θ]
  | succ k => rw [θ, derivative_pow_succ, Nat.cast_succ, pow_succ]; ring

private lemma θ_twice_pow (k : ℕ) :
    θ (θ (w ^ k)) = C ((k : ℤ) ^ 2) * w ^ k - C (2 * k * (2 * (k : ℤ) + 1)) * w ^ (k + 1) := by
  have ht : derivative w ^ 2 = 1 - 4 * w := by simp [w, derivative_mul]; ring
  have hd : θ (derivative w) = -2 * w := by simp [θ, w, derivative_mul]; ring
  rw [θ_pow, mul_assoc, θ_C_mul, θ_mul, hd, θ_pow, pow_succ]
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat]
  linear_combination C (k : ℤ) ^ 2 * w ^ k * ht

private lemma op_pow (a : ℤ) (k : ℕ) : op a (w ^ k) = derivative w *
    (C ((k : ℤ) ^ 3) * w ^ k -
      C (2 * (2 * k + 1) * ((k : ℤ) * (k + 1) - a)) * w ^ (k + 1)) := by
  rw [op, θ_twice_pow, show ∀ x y, θ (x - y) = θ x - θ y from
    fun x y => by simp [θ, mul_sub], θ_C_mul, θ_C_mul, ← pow_succ' w k, θ_pow, θ_pow]
  simp only [Nat.cast_succ, map_add, map_mul, map_sub, map_one, map_ofNat, map_pow, pow_succ w]
  ring

private def c (n k : ℕ) : ℤ := (shiftedLegendre n).coeff k * k.centralBinom

private lemma c_step (n k : ℕ) :
    c n (k + 1) * ((k + 1 : ℕ) : ℤ) ^ 3 =
      c n k * (2 * (2 * k + 1) * ((k : ℤ) * (k + 1) - n * (n + 1 : ℤ))) := by
  have hb := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ k)
  push_cast at hb ⊢
  unfold c
  calc
    _ = ((shiftedLegendre n).coeff (k + 1) * (k + 1 : ℤ) ^ 2) *
        ((k + 1 : ℤ) * (k + 1).centralBinom) := by ring
    _ = _ := by rw [coeff_step, hb]; ring

-- By `op_pow` each summand gives just two adjacent powers of `w`, times `w'`.
-- The recurrence `c_step` makes these contributions cancel in pairs.
private lemma op_sum (n : ℕ) :
    op ((n : ℤ) * (n + 1)) (∑ k ∈ range (n + 1), C (c n k) * w ^ k) = 0 := by
  let a := (n : ℤ) * (n + 1)
  let g := fun k : ℕ => -(derivative w * (C (c n k * (k : ℤ) ^ 3) * w ^ k))
  have h (k : ℕ) : op a (C (c n k) * w ^ k) = g (k + 1) - g k := by
    have hc (b : ℤ) (f : ℤ[X]) : op a (C b * f) = C b * op a f := by
      rw [op, op, mul_left_comm w (C b)]
      simp only [θ_C_mul]; ring
    rw [hc, op_pow]
    dsimp only [g]
    rw [c_step, map_mul C (c n k), map_mul C (c n k)]
    dsimp only [a]; ring
  have hs : op a (∑ k ∈ range (n + 1), C (c n k) * w ^ k) =
      ∑ k ∈ range (n + 1), op a (C (c n k) * w ^ k) := by
    simp only [op, θ, map_sum, mul_sum, sum_add_distrib, mul_add]
  rw [hs, sum_congr rfl (fun k _ => h k), sum_range_sub]
  simp [g, c, coeff_shiftedLegendre]

end LegendreSquare

open LegendreSquare in
/-- The square of the shifted Legendre polynomial of degree `n`, in the variable `X(1-X)`.
The coefficient of its `k`th power is the central binomial coefficient times the coefficient
of `X^k` in the original polynomial. -/
public theorem shiftedLegendre_sq (n : ℕ) :
    shiftedLegendre n ^ 2 = ∑ k ∈ range (n + 1),
      C ((shiftedLegendre n).coeff k * k.centralBinom) * (X * (1 - X)) ^ k := by
  change _ = ∑ k ∈ range (n + 1), C (c n k) * w ^ k
  apply sub_eq_zero.mp
  apply op_unique (a := (n : ℤ) * (n + 1))
  · have hd (a : ℤ) (f g : ℤ[X]) : op a (f - g) = op a f - op a g := by
      simp only [op, θ, map_sub, mul_sub]; ring
    rw [hd, op_sq, op_sum, sub_zero]
  · rw [coeff_sub, finsetSum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [c, coeff_zero_eq_eval_zero, show (shiftedLegendre n).eval 0 = 1 by
        rw [← coeff_zero_eq_eval_zero, coeff_shiftedLegendre]; simp]
    · intro k _ hk
      simp [w, coeff_zero_eq_eval_zero, zero_pow hk]

end

end Polynomial
