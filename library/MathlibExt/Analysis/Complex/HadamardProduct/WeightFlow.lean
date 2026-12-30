/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import MathlibExt.Analysis.Complex.HadamardProduct.WeightTrace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial weights for logarithmic coefficients

Multiplying the Chebyshev expansion by `z^m` gives a polynomial in `z`. The adjacent
coefficients above the middle term satisfy a differential identity in the real
parameter. Summing it gives weights with specified endpoints and derivative.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "X" => (Polynomial.X : Polynomial ℝ)
local notation "C" => (Polynomial.C : ℝ →+* Polynomial ℝ)

private def shifted (m : ℕ) := (Polynomial.Chebyshev.S ℝ m).comp (X + C 2)

private lemma shifted_degree (m : ℕ) : (shifted m).natDegree ≤ m := by
  rw [shifted, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m h0 h1 =>
    push_cast at h1 ⊢
    rw [Polynomial.Chebyshev.S_add_two]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X]
    omega

private def term (m r : ℕ) : Polynomial ℝ := X ^ (m - r) * (X - 1) ^ (2 * r)

private def cleared (m : ℕ) (x : ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (m + 1), C ((shifted m).coeff r * x ^ r) * term m r

private lemma eval_cleared (m : ℕ) (x : ℝ) {z : ℝ} (hz : 0 < z) :
    (cleared m x).eval z =
      z ^ m * (Polynomial.Chebyshev.S ℝ m).eval (2 + x * (z + z⁻¹ - 2)) := by
  have hs : (Polynomial.Chebyshev.S ℝ m).eval (2 + x * (z + z⁻¹ - 2)) =
      (shifted m).eval (x * (z + z⁻¹ - 2)) := by
    rw [shifted, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      add_comm]
  rw [hs, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (shifted_degree m)),
    Finset.mul_sum, cleared, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h : z ^ (m - r) * z ^ r = z ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]
  rw [term, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, pow_mul, ← h, mul_pow, show z + z⁻¹ - 2 = (z - 1) ^ 2 / z by
      field_simp
      ring, div_pow]
  field_simp

private lemma cleared_nonneg (m k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ (cleared m x).coeff k ∧ (2 * m < k → (cleared m x).coeff k = 0) := by
  obtain ⟨c, hc, he⟩ := exists_nonneg_chebyshev_expansion m hx hx'
  have heq : cleared m x =
      ∑ i, ∑ j, C (c i j) * X ^ (m - i.val + j.val) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0 : ℝ)).mono fun z hz => ?_
    change 0 < z at hz
    simp only [Set.mem_ofPred_eq, eval_cleared m x hz, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hs : (Polynomial.Chebyshev.S ℝ m).eval (2 + x * (z + z⁻¹ - 2)) =
        ∑ i, ∑ j, c i j * z ^ j.val * (z⁻¹) ^ i.val := by
      apply (algebraMap ℝ ℂ).injective
      rw [Polynomial.Chebyshev.algebraMap_eval_S]
      simp only [map_add, map_sub, map_mul, map_sum, map_ofNat, map_inv₀, map_pow]
      exact he z (Complex.ofReal_ne_zero.mpr hz.ne')
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : z ^ (m - i.val) * z ^ i.val = z ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
    rw [pow_add, inv_pow, ← hi]
    field_simp
  rw [heq]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc i j) (by split <;> norm_num)
  · intro h
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      by rw [ite_eq_right (by omega), mul_zero]

private lemma cleared_one (m : ℕ) :
    cleared m 1 = ∑ i ∈ Finset.range (m + 1), X ^ (2 * i) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono fun z hz => ?_
  change 0 < z at hz
  simp only [Set.mem_ofPred_eq, eval_cleared m 1 hz, one_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [show 2 + (z + z⁻¹ - 2) = z⁻¹ + z by ring, chebyshev_sum _ _ (inv_mul_cancel₀ hz.ne'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : z ^ (m - i) * z ^ i = z ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [two_mul, pow_add, inv_pow, ← h]
  field_simp

private lemma adjacent_one (m k : ℕ) (hk : k ≤ m) :
    (cleared m 1).coeff (m + k) + (cleared m 1).coeff (m + (k + 1)) = 1 := by
  rw [cleared_one]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem ((m + k + 1) / 2) (Finset.mem_range.mpr (by omega))]
  · split_ifs <;> first | omega | norm_num
  · intro b _ h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add]

/-- Multiply `Polynomial.derivative_pow` by the base polynomial to avoid subtraction
in the exponent, including at exponent zero. -/
private lemma pow_deriv (P : Polynomial ℝ) (n : ℕ) :
    P * Polynomial.derivative (P ^ n) = C n * P ^ n * Polynomial.derivative P := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_pow, Nat.add_sub_cancel, pow_succ]
    ring

private lemma term_deriv (m r : ℕ) (hr : r ≤ m) :
    (X + 1) * (C r * term m r) =
      (X - 1) * (X * Polynomial.derivative (term m r) - C m * term m r) := by
  have h₁ := pow_deriv X (m - r)
  have h₂ := pow_deriv (X - 1) (2 * r)
  rw [Polynomial.derivative_X, Nat.cast_sub hr, map_sub] at h₁
  rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero,
    Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat] at h₂
  rw [term, Polynomial.derivative_mul]
  linear_combination -(X - 1) * (X - 1) ^ (2 * r) * h₁ - X * X ^ (m - r) * h₂

private lemma term_coeff (m r k : ℕ) (hr : r ≤ m) :
    r * ((term m r).coeff (m + k) + (term m r).coeff (m + (k + 1))) =
      k * (term m r).coeff (m + k) - (↑k + 1) * (term m r).coeff (m + (k + 1)) := by
  have hd (p : Polynomial ℝ) (n : ℕ) :
      (X * Polynomial.derivative p).coeff n = p.coeff n * n := by
    cases n <;> simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
  have he := congrArg (fun p : Polynomial ℝ => p.coeff (m + k + 1)) (term_deriv m r hr)
  simp only [add_mul, one_mul, sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hd, Nat.cast_add, Nat.cast_one] at he
  rw [← Nat.add_assoc]
  linear_combination he

private def coeffPoly (m k : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    C ((shifted m).coeff r * (term m r).coeff (m + k)) * X ^ r

private lemma eval_coeffPoly (m k : ℕ) (x : ℝ) :
    (coeffPoly m k).eval x = (cleared m x).coeff (m + k) := by
  simp only [coeffPoly, cleared, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

private lemma coeffPoly_terminal (m : ℕ) : coeffPoly m (m + 1) = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).mono fun x hx => ?_
  rw [Set.mem_ofPred_eq, eval_coeffPoly, Polynomial.eval_zero]
  exact (cleared_nonneg m _ hx.1 hx.2).2 (by omega)

private lemma coeffPoly_zero (m k : ℕ) (hk : 0 < k) : (coeffPoly m k).eval 0 = 0 := by
  have he : cleared m 0 = C ((Polynomial.Chebyshev.S ℝ m).eval 2) * X ^ m := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0 : ℝ)).mono fun z hz => ?_
    change 0 < z at hz
    simp [eval_cleared m 0 hz, mul_comm]
  rw [eval_coeffPoly, he, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega),
    mul_zero]

private lemma coeffPoly_step (m k : ℕ) :
    X * Polynomial.derivative (coeffPoly m k + coeffPoly m (k + 1)) =
      C k * coeffPoly m k - C (↑k + 1) * coeffPoly m (k + 1) := by
  have h (a : ℝ) (r : ℕ) :
      X * Polynomial.derivative (C a * X ^ r) = C a * C r * X ^ r := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, mul_left_comm,
      pow_deriv, Polynomial.derivative_X, mul_one, mul_assoc]
  simp only [coeffPoly, Polynomial.derivative_add, map_sum, mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, h]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [← mul_assoc, ← map_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
  congr 2
  linear_combination (shifted m).coeff r * term_coeff m r k (Nat.le_of_lt_succ
    (Finset.mem_range.mp hr))

private def tailWeight (m k : ℕ) : Polynomial ℝ :=
  ∑ l ∈ Finset.Ico k (m + 1), (coeffPoly m l + coeffPoly m (l + 1))

private lemma tailWeight_deriv (m k : ℕ) (hk : k ≤ m) :
    X * Polynomial.derivative (tailWeight m k) = C k * coeffPoly m k := by
  rw [tailWeight, map_sum, Finset.mul_sum]
  simp_rw [coeffPoly_step]
  have h := Finset.sum_Ico_sub (fun i => C i * coeffPoly m i) (Nat.le_succ_of_le hk)
  simp only [Nat.cast_add, Nat.cast_one, coeffPoly_terminal, mul_zero] at h
  rw [Finset.sum_sub_distrib] at h ⊢
  linear_combination -h

private lemma tailWeight_one (m k : ℕ) (hk : k ≤ m) :
    (tailWeight m k).eval 1 = (m : ℝ) + 1 - k := by
  rw [tailWeight, Polynomial.eval_finsetSum]
  calc
    _ = ∑ _l ∈ Finset.Ico k (m + 1), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Polynomial.eval_add, eval_coeffPoly, eval_coeffPoly]
      exact adjacent_one m l (Nat.le_of_lt_succ (Finset.mem_Ico.mp hl).2)
    _ = _ := by simp [Nat.cast_sub (Nat.le_succ_of_le hk)]

private lemma tailWeight_zero (m k : ℕ) (hk : 0 < k) :
    (tailWeight m k).eval 0 = 0 := by
  rw [tailWeight, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' := hk.trans_le (Finset.mem_Ico.mp hl).1
  rw [Polynomial.eval_add, coeffPoly_zero _ _ hl', coeffPoly_zero _ _ (Nat.succ_pos _), add_zero]

/-- For every natural number `m` there are real polynomials `w k` and `τ k` vanishing
identically at index `m + 1`. For `1 ≤ k ≤ m`, the values of `τ k` at zero and one are
zero and `m + 1 - k`, respectively. On `[0,1]`, `w k` is nonnegative. The consecutive
difference `τ k - τ (k+1)` is `w k + w (k+1)`, and `X (τ k)′ = k w k`. -/
public theorem exists_polynomial_weights (m : ℕ) :
    ∃ w τ : ℕ → Polynomial ℝ, w (m + 1) = 0 ∧ τ (m + 1) = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m →
        (τ k).eval 0 = 0 ∧ (τ k).eval 1 = (m : ℝ) + 1 - k ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (w k).eval x) ∧
        τ k - τ (k + 1) = w k + w (k + 1) ∧
        X * Polynomial.derivative (τ k) = C k * w k := by
  refine ⟨coeffPoly m, tailWeight m, coeffPoly_terminal m, by simp [tailWeight],
    fun k hk hkm => ⟨tailWeight_zero m k hk, tailWeight_one m k hkm, ?_, ?_,
      tailWeight_deriv m k hkm⟩⟩
  · intro x hx
    rw [eval_coeffPoly]
    exact (cleared_nonneg m _ hx.1 hx.2).1
  · rw [tailWeight, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hkm), tailWeight,
      add_sub_cancel_right]

end MathlibExt.Analysis.Complex.HadamardProduct
