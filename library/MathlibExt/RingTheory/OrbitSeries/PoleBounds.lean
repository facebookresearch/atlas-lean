/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two coefficients of a rational series at one

Clear the pole at one and use the variable `1 - X`, so the linear term is the negative
of the derivative. The remaining denominator has nonnegative coefficients and is positive
at one. This allows comparison of pole bounds by finite differences, without evaluating
an infinite series. For positive weights, each factor `1 - X^w` of the original denominator
contributes one `1 - X` and a geometric sum to the remaining denominator.
-/

@[expose] public section

namespace MathlibExt.OrbitSeries

open Polynomial

/-- After multiplying `F` by `(1 - X)^n`, a rational representation `A / B` has constant
and linear terms `a` and `b` in `1 - X`. The denominator must have nonnegative coefficients
and be positive at one. The exponent `n` need not be the exact pole order. -/
def PoleJet (F : PowerSeries ℚ) (n : ℕ) (a b : ℚ) : Prop :=
  ∃ A B : ℚ[X], (∀ i, 0 ≤ B.coeff i) ∧ 0 < B.eval 1 ∧
    ((B * (1 - X) ^ n : ℚ[X]) : PowerSeries ℚ) * F = (A : PowerSeries ℚ) ∧
    A.eval 1 = B.eval 1 * a ∧ (derivative A).eval 1 = (derivative B).eval 1 * a - B.eval 1 * b

/-- Multiplication by `(1 - X)^n` gives a rational series with a polynomial denominator
having nonnegative coefficients and positive value at one. -/
def PoleBound (F : PowerSeries ℚ) (n : ℕ) : Prop := ∃ a b, PoleJet F n a b

variable {F G : PowerSeries ℚ} {n m : ℕ} {a b c d : ℚ} {A B : ℚ[X]}

private theorem sum_difference (F : PowerSeries ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i ((1 - PowerSeries.X) * F) =
      PowerSeries.coeff k F := by
  induction k with
  | zero => simp [one_sub_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, one_sub_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    ring

private theorem negative_tail (hc : c < 0)
    (h : ∃ N, ∀ i ≥ N, PowerSeries.coeff i ((1 - PowerSeries.X) * F) ≤ c) :
    ∃ N, ∀ i ≥ N, PowerSeries.coeff i F ≤ c := by
  obtain ⟨N, hN⟩ := h
  have step (i : ℕ) (hi : N ≤ i) :
      PowerSeries.coeff (i + 1) F ≤ PowerSeries.coeff i F + c := by
    have h := hN (i + 1) (by omega)
    rw [one_sub_mul, map_sub, PowerSeries.coeff_succ_X_mul] at h
    linarith
  have estimate (k : ℕ) :
      PowerSeries.coeff (N + k) F ≤ PowerSeries.coeff N F + k * c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      exact (step (N + k) (by omega)).trans (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt ((PowerSeries.coeff N F - c) / (-c))
  rw [div_lt_iff₀ (neg_pos.mpr hc)] at hk
  refine ⟨N + k, fun i hi => ?_⟩
  induction i, hi using Nat.le_induction with
  | base => linarith [estimate k]
  | succ i hi ih => exact (step i (by omega)).trans (by linarith)

private theorem negative_tail_pow (hc : c < 0) (n : ℕ)
    (h : ∃ N, ∀ i ≥ N, PowerSeries.coeff i ((1 - PowerSeries.X) ^ n * F) ≤ c) :
    ∃ N, ∀ i ≥ N, PowerSeries.coeff i F ≤ c := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ', mul_assoc] at h
    exact ih (negative_tail hc h)

private theorem numerator_nonneg (hf : ∀ i, 0 ≤ PowerSeries.coeff i F)
    (he : (1 - PowerSeries.X) ^ n * F = (A : PowerSeries ℚ)) : 0 ≤ A.eval 1 := by
  cases n with
  | zero =>
    simp only [pow_zero, one_mul] at he
    rw [eval_eq_sum_range]
    apply Finset.sum_nonneg
    intro i _
    simpa [he] using hf i
  | succ n =>
    rw [pow_succ', mul_assoc] at he
    by_contra! hn
    have tail : ∃ N, ∀ i ≥ N,
        PowerSeries.coeff i ((1 - PowerSeries.X) ^ n * F) ≤ A.eval 1 := by
      refine ⟨A.natDegree, fun i hi => ?_⟩
      rw [← sum_difference, he, eval_eq_sum_range' (Nat.lt_succ_of_le hi)]
      simp
    obtain ⟨k, hk⟩ := negative_tail_pow hn n tail
    exact hn.not_ge ((hf k).trans (hk k le_rfl))

private theorem product_nonneg (ha : ∀ i, 0 ≤ A.coeff i) (hb : ∀ i, 0 ≤ B.coeff i)
    (i : ℕ) : 0 ≤ (A * B).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (ha p.1) (hb p.2)

private theorem jet_of_equation (hb : ∀ i, 0 ≤ B.coeff i) (hp : 0 < B.eval 1)
    (he : ((B * (1 - X) ^ n : ℚ[X]) : PowerSeries ℚ) * F = (A : PowerSeries ℚ))
    (ha : A.eval 1 = B.eval 1 * a) : ∃ b, PoleJet F n a b := by
  refine ⟨((derivative B).eval 1 * a - (derivative A).eval 1) / B.eval 1,
    A, B, hb, hp, he, ha, ?_⟩
  rw [mul_div_cancel₀ _ hp.ne']
  ring

/-- If `PoleJet F n a b` holds, there exist rational polynomials `A, B` with `B(1) ≠ 0`
and `B (1 - X)^n F = A` as formal series. The value of `A/B` at one is `a` and the negative
of its derivative there is `b`. -/
theorem PoleJet.witness (h : PoleJet F n a b) :
    ∃ A B : ℚ[X], B.eval 1 ≠ 0 ∧
      ((B * (1 - X) ^ n : ℚ[X]) : PowerSeries ℚ) * F = (A : PowerSeries ℚ) ∧
      A.eval 1 / B.eval 1 = a ∧
      (A.eval 1 * (derivative B).eval 1 - (derivative A).eval 1 * B.eval 1) / B.eval 1 ^ 2 = b := by
  obtain ⟨A, B, _, hp, he, ha, hb⟩ := h
  refine ⟨A, B, hp.ne', he, ?_, ?_⟩
  · rw [ha, mul_div_cancel_left₀ _ hp.ne']
  · rw [div_eq_iff (pow_ne_zero 2 hp.ne'), ha, hb]
    ring

/-- A coefficientwise nonnegative series has nonnegative constant term after clearing
the pole at one with exponent `n` as in `PoleJet`. -/
theorem PoleJet.nonneg (h : PoleJet F n a b) (hf : ∀ i, 0 ≤ PowerSeries.coeff i F) : 0 ≤ a := by
  obtain ⟨A, B, hc, hp, he, ha, _⟩ := h
  have hbf (i : ℕ) : 0 ≤ PowerSeries.coeff i ((B : PowerSeries ℚ) * F) := by
    rw [PowerSeries.coeff_mul]
    simp only [coeff_coe]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hc p.1) (hf p.2)
  rw [coe_mul, coe_pow, coe_sub, coe_one, coe_X, mul_comm (B : PowerSeries ℚ), mul_assoc] at he
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero, ← ha]
  exact numerator_nonneg hbf he

/-- At the same exponent, subtraction subtracts the two coefficients separately. -/
theorem PoleJet.sub (h : PoleJet F n a b) (k : PoleJet G n c d) :
    PoleJet (F - G) n (a - c) (b - d) := by
  obtain ⟨P, Q, hQ, hq, hf, ha, hb⟩ := h
  obtain ⟨R, S, hS, hs, hg, hc, hd⟩ := k
  refine ⟨P * S - R * Q, Q * S, product_nonneg hQ hS, by rw [eval_mul]; exact mul_pos hq hs,
    ?_, ?_, ?_⟩
  · rw [coe_sub, coe_mul P, coe_mul R, ← hf, ← hg]
    simp only [coe_mul]
    ring
  · rw [eval_sub, eval_mul, eval_mul, eval_mul, ha, hc]
    ring
  · simp only [derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul, ha, hb, hc, hd]
    ring

/-- At a fixed exponent the two coefficients are independent of the rational representation. -/
theorem PoleJet.unique (h : PoleJet F n a b) (k : PoleJet F n c d) : a = c ∧ b = d := by
  obtain ⟨P, Q, _, he, ha, hb⟩ := (h.sub k).witness
  have hp : P = 0 := by simpa using he.symm
  constructor
  · apply sub_eq_zero.mp
    simpa [hp] using ha.symm
  · apply sub_eq_zero.mp
    simpa [hp] using hb.symm

/-- At the same exponent the constant term after clearing the pole respects coefficientwise
comparison of the original series. -/
theorem PoleJet.leading_le (h : PoleJet F n a b) (k : PoleJet G n c d)
    (hle : ∀ i, PowerSeries.coeff i F ≤ PowerSeries.coeff i G) : a ≤ c := by
  apply sub_nonneg.mp
  exact (k.sub h).nonneg fun i => by rw [map_sub]; exact sub_nonneg.mpr (hle i)

/-- Delaying the series by `s` places leaves its first coefficient at exponent `n` unchanged
and subtracts `s` times the first from the second. -/
theorem PoleJet.delay (h : PoleJet F n a b) (s : ℕ) :
    PoleJet (PowerSeries.X ^ s * F) n a (b - s * a) := by
  obtain ⟨P, Q, hQ, hq, he, ha, hb⟩ := h
  refine ⟨X ^ s * P, Q, hQ, hq, ?_, ?_, ?_⟩
  · rw [coe_mul (X ^ s), coe_pow, coe_X, ← he]
    ring
  · simp [ha]
  · simp only [derivative_mul, derivative_X_pow, eval_add, eval_mul, eval_pow, eval_X,
      eval_C, one_pow, ha, hb]
    ring

/-- At the next exponent the constant term is zero and the linear term is the old constant. -/
theorem PoleJet.raise (h : PoleJet F n a b) : PoleJet F (n + 1) 0 a := by
  obtain ⟨P, Q, hQ, hq, he, ha, _⟩ := h
  refine ⟨(1 - X) * P, Q, hQ, hq, ?_, ?_, ?_⟩
  · rw [pow_succ, ← mul_assoc, coe_mul _ (1 - X), coe_mul (1 - X), ← he]
    ring
  · simp
  · simp [derivative_mul, ha]

/-- If `PoleJet F (n + 1) 0 b` holds, there exists a second coefficient `c` such that
`PoleJet F n b c` holds. -/
theorem PoleJet.lower (h : PoleJet F (n + 1) 0 b) : ∃ c, PoleJet F n b c := by
  obtain ⟨P, Q, hQ, hq, he, ha, hb⟩ := h
  have hd : 1 - X ∣ P := by
    rw [← neg_sub, neg_dvd, ← C_1 (R := ℚ), dvd_iff_isRoot, IsRoot.def, ha, mul_zero]
  obtain ⟨T, rfl⟩ := hd
  apply jet_of_equation (A := T) hQ hq
  · have hn : ((1 - X : ℚ[X]) : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have ht := congrArg (PowerSeries.coeff 0) hz
      simp at ht
    apply mul_left_cancel₀ hn
    rw [pow_succ, ← mul_assoc, coe_mul _ (1 - X), coe_mul (1 - X)] at he
    rw [← he]
    ring
  · simpa [derivative_mul] using hb

/-- A nonnegative integral exponent can be increased in a pole bound. -/
theorem PoleBound.weaken (h : PoleBound F n) (hle : n ≤ m) : PoleBound F m := by
  induction m, hle using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨a, b, h⟩ := ih
    exact ⟨0, a, h.raise⟩

/-- For a finite product of factors `1 - X^w` with positive integral weights, clearing
the product to give a polynomial bounds the pole by the number of factors. -/
theorem PoleBound.of_weights {ι : Type*} (s : Finset ι) (w : ι → ℕ) (hw : ∀ i ∈ s, 0 < w i)
    (he : ((∏ i ∈ s, (1 - X ^ w i) : ℚ[X]) : PowerSeries ℚ) * F = (A : PowerSeries ℚ)) :
    PoleBound F s.card := by
  let q (i : ι) : ℚ[X] := ∑ j ∈ Finset.range (w i), X ^ j
  let B := ∏ i ∈ s, q i
  have hq : (∀ j, 0 ≤ B.coeff j) ∧ 0 < B.eval 1 := by
    apply Finset.prod_induction q (fun P => (∀ j, 0 ≤ P.coeff j) ∧ 0 < P.eval 1)
    · intro P Q hP hQ
      exact ⟨product_nonneg hP.1 hQ.1, by rw [eval_mul]; exact mul_pos hP.2 hQ.2⟩
    · exact ⟨fun j => by rw [coeff_one]; split <;> simp, by simp⟩
    · intro i hi
      constructor
      · intro j
        rw [finsetSum_coeff]
        exact Finset.sum_nonneg fun k _ => by rw [coeff_X_pow]; split <;> simp
      · simpa [q, eval_finsetSum] using hw i hi
  have eq : (∏ i ∈ s, (1 - X ^ w i) : ℚ[X]) = B * (1 - X) ^ s.card := by
    simp_rw [← geom_sum_mul_neg X, Finset.prod_mul_distrib, Finset.prod_const]
    rfl
  rw [eq] at he
  exact ⟨A.eval 1 / B.eval 1, jet_of_equation hq.1 hq.2 he (mul_div_cancel₀ _ hq.2.ne').symm⟩

/-- If `F` admits some pole bound, has nonnegative coefficients, and is dominated
coefficientwise by `G`, then any pole bound on `G` is also a bound on `F`. -/
theorem PoleBound.of_le (h : PoleBound F n) (k : PoleBound G m)
    (hf : ∀ i, 0 ≤ PowerSeries.coeff i F)
    (hle : ∀ i, PowerSeries.coeff i F ≤ PowerSeries.coeff i G) : PoleBound F m := by
  induction n with
  | zero => exact h.weaken (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : m ≤ n
    · obtain ⟨a, b, hj⟩ := h
      obtain ⟨c, d, hk⟩ := k.weaken hn
      have e := le_antisymm (hj.leading_le hk.raise hle) (hj.nonneg hf)
      subst a
      exact ih ⟨b, hj.lower⟩
    · exact h.weaken (Nat.lt_of_not_ge hn)

end MathlibExt.OrbitSeries
