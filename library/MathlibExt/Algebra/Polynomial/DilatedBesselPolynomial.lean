/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Algebra.Polynomial.BesselPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset

/-!
# Connection coefficients for a dilated Bessel polynomial

The Bessel polynomials `q_s` are normalized so that `q_s(0) = 1` (`normalizedBesselPolynomial`).
They are multiples of the classical Bessel polynomials of `MetaMathlibExt.besselPolynomial` with the
coefficients in reverse order (`coeff_normalizedBesselPolynomial_sub`).

For `0 ≤ a ≤ 1`, `normalizedBesselPolynomial_dilation` expands the dilated polynomial `q_n(a u)` in
the polynomials `q_j(u)`, `j ≤ n`. The coefficients are explicit (`dilationCoeff`), nonnegative and
have sum `1`.

Source: Christian Berg and Christophe Vignat,
[*Linearization coefficients of Bessel polynomials and properties of Student
$t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27**
(2008), no. 1, 15–32.
-/

@[expose] public section

open Polynomial Finset

namespace MathlibExt.BesselPolynomial

/-- **Normalized Bessel polynomial.** For a natural number $s$, the real polynomial
$$q_s(u) = \sum_{r=0}^{s} \frac{2^r s! \, (2s-r)!}{(2s)! \, (s-r)! \, r!} \, u^r.$$

This is not the classical normalization: $q_s$ is $\frac{2^s s!}{(2s)!}$ times the classical Bessel
polynomial `MetaMathlibExt.besselPolynomial` of degree $s$ with its coefficients in reverse order.

Source: Christian Berg and Christophe Vignat,
[*Linearization coefficients of Bessel polynomials and properties of Student
$t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27**
(2008), no. 1, 15–32. Locators in arXiv:math/0506458v1: (1)–(2), p. 1, for the normalization. -/
noncomputable def normalizedBesselPolynomial (s : ℕ) : ℝ[X] :=
  ∑ r ∈ range (s + 1), C (2 ^ r * s.factorial * (2 * s - r).factorial /
    ((2 * s).factorial * (s - r).factorial * r.factorial) : ℝ) * X ^ r

/-- **Connection coefficients of the dilated Bessel polynomials.** For natural numbers $j \le n$
and a real number $a$, the number $c_j^{(n)}(a)$ is $a^n$ if $j = n$, and otherwise
$$c_j^{(n)}(a) = a^j \frac{\binom{n}{j}}{\binom{2n}{2j}}
\sum_{r=1}^{\min(n-j,j+1)} \binom{n+1}{j+1-r} \binom{n-j-1}{r-1} (1-a)^r.$$
For $j > n$ the value is $0$.

Source: Christian Berg and Christophe Vignat,
[*Linearization coefficients of Bessel polynomials and properties of Student
$t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27**
(2008), no. 1, 15–32. Locators in arXiv:math/0506458v1: Theorem 2.1, pp. 3–4, for the coefficient
formula. -/
noncomputable def dilationCoeff (n j : ℕ) (a : ℝ) : ℝ :=
  if j = n then a ^ n
  else a ^ j * (n.choose j / (2 * n).choose (2 * j)) *
    ∑ r ∈ Icc 1 (min (n - j) (j + 1)),
      (n + 1).choose (j + 1 - r) * (n - j - 1).choose (r - 1) * (1 - a) ^ r

/-- **Normalized and classical Bessel polynomials.** Let $q_s$ be the normalized Bessel polynomial
and $y_s$ the classical one. For $0 \le k \le s$, the coefficient of $u^{s-k}$ in $q_s$ is
$\frac{2^s s!}{(2s)!}$ times the coefficient of $x^k$ in $y_s$. -/
theorem coeff_normalizedBesselPolynomial_sub {s k : ℕ} (hk : k ≤ s) :
    (normalizedBesselPolynomial s).coeff (s - k) =
      2 ^ s * s.factorial / (2 * s).factorial *
        ((MetaMathlibExt.besselPolynomial s).coeff k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [normalizedBesselPolynomial, MetaMathlibExt.besselPolynomial, coeff_X_pow, pow_add,
    show 2 * (k + m) - m = k + m + k by omega]
  field_simp

-- In the lemmas below, `q` stands for `normalizedBesselPolynomial`.
private theorem coeff_q (s r : ℕ) : (normalizedBesselPolynomial s).coeff r =
    if r ≤ s then (2 ^ r * s.factorial * (2 * s - r).factorial /
      ((2 * s).factorial * (s - r).factorial * r.factorial) : ℝ) else 0 := by
  simp [normalizedBesselPolynomial, coeff_X_pow]

private theorem coeff_q_zero (s : ℕ) : (normalizedBesselPolynomial s).coeff 0 = 1 := by
  have h1 : ((2 * s).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (s.factorial : ℝ) ≠ 0 := by positivity
  rw [coeff_q, ite_eq_left s.zero_le]
  simp
  field_simp

private theorem coeff_q_one (s : ℕ) : (normalizedBesselPolynomial (s + 1)).coeff 1 = 1 := by
  rw [coeff_q, ite_eq_left (by omega), show 2 * (s + 1) - 1 = 2 * s + 1 by omega,
    show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Nat.factorial_succ (2 * s + 1),
    Nat.factorial_succ s, Nat.add_sub_cancel, Nat.factorial_one]
  push_cast
  field_simp
  ring

private theorem q_succ_succ (n : ℕ) : normalizedBesselPolynomial (n + 2) =
    normalizedBesselPolynomial (n + 1) +
      C (1 / ((2 * n + 1) * (2 * n + 3)) : ℝ) * (X ^ 2 * normalizedBesselPolynomial n) := by
  ext r
  rw [coeff_add, coeff_C_mul]
  rcases r with _ | _ | k
  · rw [coeff_X_pow_mul', coeff_q_zero, coeff_q_zero]; simp
  · rw [coeff_X_pow_mul', zero_add, coeff_q_one, coeff_q_one]; simp
  rw [coeff_X_pow_mul]
  simp only [coeff_q]
  rcases lt_or_ge n k with h | h
  · simp [show ¬ k + 2 ≤ n + 2 by omega, show ¬ k + 2 ≤ n + 1 by omega, h.not_ge]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have f1 : (k + m + 2).factorial = (k + m + 2) * ((k + m + 1) * (k + m).factorial) := rfl
  have f2 : (2 * (k + m + 2)).factorial = (2 * (k + m) + 4) * ((2 * (k + m) + 3) *
    ((2 * (k + m) + 2) * ((2 * (k + m) + 1) * (2 * (k + m)).factorial))) := rfl
  have f3 : (k + m + 1).factorial = (k + m + 1) * (k + m).factorial := rfl
  have f4 : (2 * (k + m + 1)).factorial = (2 * (k + m) + 2) * ((2 * (k + m) + 1) *
    (2 * (k + m)).factorial) := rfl
  have f5 : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := rfl
  have f6 : (2 * (k + m + 2) - (k + 2)).factorial = (k + 2 * m + 2) * ((k + 2 * m + 1) *
    (k + 2 * m).factorial) := by
    rw [show 2 * (k + m + 2) - (k + 2) = k + 2 * m + 1 + 1 by omega]; rfl
  rw [ite_eq_left (show k + 2 ≤ k + m + 2 by omega), ite_eq_left (show k ≤ k + m by omega), f1,
    f2, f5, f6, show 2 * (k + m) - k = k + 2 * m by omega, show k + m + 2 - (k + 2) = m by omega,
    show k + m - k = m by omega]
  rcases m with _ | m
  · rw [ite_eq_right (show ¬ k + 2 ≤ k + 0 + 1 by omega)]
    push_cast
    field_simp
    ring
  · rw [ite_eq_left (show k + 2 ≤ k + (m + 1) + 1 by omega), f3, f4,
      show 2 * (k + (m + 1) + 1) - (k + 2) = k + 2 * (m + 1) by omega,
      show k + (m + 1) + 1 - (k + 2) = m by omega, Nat.factorial_succ m]
    push_cast
    field_simp
    ring

-- `(1 + X) ^ N (1 + b X) ^ m`
private noncomputable def gen (b : ℝ) (N m : ℕ) : ℝ[X] := (1 + X) ^ N * (1 + C b * X) ^ m

private theorem coeff_gen (b : ℝ) (N m j : ℕ) : (gen b N m).coeff j =
    ∑ i ∈ range (j + 1), (N.choose (j - i) * m.choose i * b ^ i : ℝ) := by
  have h : (1 + C b * X : ℝ[X]) ^ m = ((1 + X) ^ m).comp (C b * X) := by simp
  rw [gen, h, mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i k => (((1 + X : ℝ[X]) ^ m).comp (C b * X)).coeff i * ((1 + X : ℝ[X]) ^ N).coeff k)]
  refine sum_congr rfl fun i _ => ?_
  rw [comp_C_mul_X_coeff, coeff_one_add_X_pow, coeff_one_add_X_pow]
  ring

private theorem coeff_gen_zero (b : ℝ) (N j : ℕ) : (gen b N 0).coeff j = N.choose j := by
  rw [gen, pow_zero, mul_one, coeff_one_add_X_pow]

private theorem gen_rec (b : ℝ) (p j : ℕ) :
    (2 * p + 3) * ((gen b (p + j + 3) (p + 1)).coeff j -
        (X ^ 2 * gen b (p + j + 1) (p + 1)).coeff j) =
      (2 * (p + j) + 3) * (gen b (p + j + 2) p).coeff j -
        (1 - b) * (2 * j + 1) * (X * gen b (p + j + 1) p).coeff j := by
  have h0 : (C 2 * (X * derivative (gen b (p + j + 2) (p + 1)) -
      C (j : ℝ) * gen b (p + j + 2) (p + 1))).coeff j = 0 := by
    rw [coeff_C_mul, coeff_sub, coeff_C_mul]
    rcases j with _ | j
    · simp
    · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have h : C (2 * p + 3 : ℝ) * (gen b (p + j + 3) (p + 1) - X ^ 2 * gen b (p + j + 1) (p + 1)) -
      C (2 * (p + j) + 3 : ℝ) * gen b (p + j + 2) p +
      C ((1 - b) * (2 * j + 1)) * (X * gen b (p + j + 1) p) =
      C 2 * (X * derivative (gen b (p + j + 2) (p + 1)) -
        C (j : ℝ) * gen b (p + j + 2) (p + 1)) := by
    simp only [gen, derivative_mul, derivative_pow, derivative_one, derivative_X,
      derivative_C, Nat.add_sub_cancel, map_mul, map_add, map_sub, map_one, map_ofNat, map_natCast,
      show p + j + 2 - 1 = p + j + 1 by omega]
    push_cast
    ring
  rw [← h, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_sub] at h0
  linear_combination h0

-- `(2 m - 1)!!`
private noncomputable def dfac (m : ℕ) : ℝ := (2 * m).factorial / (2 ^ m * m.factorial)

private theorem dfac_pos (m : ℕ) : 0 < dfac m := by unfold dfac; positivity

private theorem dfac_succ (m : ℕ) : dfac (m + 1) = (2 * m + 1) * dfac m := by
  rw [dfac, dfac, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ (2 * m), Nat.factorial_succ m]
  push_cast
  field_simp
  ring

private theorem choose_ratio (m j : ℕ) : ((m + j).choose j : ℝ) / (2 * (m + j)).choose (2 * j) =
    dfac j * dfac m / dfac (m + j) := by
  rw [Nat.cast_choose ℝ (Nat.le_add_left j m), Nat.cast_choose ℝ (by omega),
    Nat.add_sub_cancel, show 2 * (m + j) - 2 * j = 2 * m by omega]
  unfold dfac
  field_simp
  ring

private theorem dilationCoeff_self (n : ℕ) (a : ℝ) : dilationCoeff n n a = a ^ n :=
  ite_eq_left rfl

private theorem dilationCoeff_of_lt {n j : ℕ} (h : n < j) (a : ℝ) : dilationCoeff n j a = 0 := by
  simp [dilationCoeff, h.ne', Nat.choose_eq_zero_of_lt h]

private theorem dilationCoeff_eq (p j : ℕ) (a : ℝ) : dilationCoeff (p + 1 + j) j a =
    a ^ j * (dfac j * dfac (p + 1) / dfac (p + 1 + j)) *
      ((1 - a) * (gen (1 - a) (p + j + 2) p).coeff j) := by
  rw [dilationCoeff, ite_eq_right (by omega), choose_ratio, coeff_gen]
  congr 1
  have hsub : Icc 1 (min (p + 1) (j + 1)) ⊆ Ico (0 + 1) (j + 1 + 1) := fun r hr => by
    simp only [mem_Icc, le_min_iff, mem_Ico] at hr ⊢
    omega
  rw [mul_sum, show p + 1 + j - j = p + 1 by omega, show p + 1 - 1 = p by omega,
    show p + 1 + j + 1 = p + j + 2 by omega, sum_subset hsub fun r hr hr' => ?_,
    ← sum_Ico_add', range_eq_Ico]
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, Nat.add_sub_cancel]
    ring
  · simp only [mem_Icc, mem_Ico, le_min_iff] at hr hr'
    rw [Nat.choose_eq_zero_of_lt (show p < r - 1 by omega)]
    simp

-- The coefficients of `X ^ 2 * ∑ c_k q_k` in the `q_j` are `shift (j - 1) - shift j`.
private noncomputable def shift (n : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (2 * k + 1) * (2 * k + 3) * dilationCoeff n k a

private noncomputable def shift₂ (n : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => shift n a k

private theorem mul_shift (p j : ℕ) (a : ℝ) : a * shift (p + j) a j =
    a ^ j * ((2 * j + 1) * dfac j * dfac (p + 1) / dfac (p + j)) *
      ((1 - a) * (X * gen (1 - a) (p + j + 1) p).coeff j) := by
  rcases j with _ | i
  · simp [shift]
  · rw [shift, show p + (i + 1) = p + 1 + i by omega, dilationCoeff_eq, coeff_X_mul, dfac_succ i,
      show p + 1 + i + 1 = p + i + 2 by omega]
    push_cast
    ring

private theorem sq_mul_shift₂ (p j : ℕ) (a : ℝ) : a ^ 2 * shift₂ (p + j) a j =
    a ^ j * (dfac j * dfac (p + 2) / dfac (p + j)) *
      ((1 - a) * (X ^ 2 * gen (1 - a) (p + j + 1) (p + 1)).coeff j) := by
  rcases j with _ | _ | i
  · simp [shift₂]
  · simp [shift₂, shift, coeff_X_pow_mul']
  · rw [shift₂, shift, show p + (i + 1 + 1) = p + 1 + 1 + i by omega, dilationCoeff_eq,
      coeff_X_pow_mul, dfac_succ (i + 1), dfac_succ i,
      show p + 1 + 1 + i + 1 = p + 1 + i + 2 by omega]
    push_cast
    ring

private theorem dilationCoeff_rec (n j : ℕ) (hj : j ≤ n + 2) (a : ℝ) :
    dilationCoeff (n + 2) j a = dilationCoeff (n + 1) j a +
      1 / ((2 * n + 1) * (2 * n + 3)) * a ^ 2 * (shift₂ n a j - shift n a j) := by
  rcases lt_or_ge n j with h | h
  · obtain rfl | rfl : j = n + 1 ∨ j = n + 2 := by omega
    · have hn : dfac n ≠ 0 := (dfac_pos n).ne'
      have h1 := dilationCoeff_eq 0 (n + 1) a
      rw [show 0 + 1 + (n + 1) = n + 2 by omega, dfac_succ (n + 1), coeff_gen_zero,
        show 0 + (n + 1) + 2 = n + 1 + 2 by omega, Nat.choose_symm_add, Nat.cast_choose_two] at h1
      have h2 : a ^ 2 * shift₂ n a (n + 1) =
          a ^ (n + 1) * ((n + 1) * n / 2 * (2 * n + 1)) * (1 - a) := by
        rcases n with _ | m
        · simp [shift₂, shift]
        · rw [shift₂, shift, show m + 1 = 0 + 1 + m by omega, dilationCoeff_eq, coeff_gen_zero,
            show 0 + 1 + m = m + 1 by omega, show 0 + m + 2 = m + 2 by omega, Nat.choose_symm_add,
            Nat.cast_choose_two, dfac_succ m]
          have := (dfac_pos m).ne'
          simp [dfac]
          field_simp
          ring
      rw [h1, dilationCoeff_self, mul_assoc _ (a ^ 2), mul_sub (a ^ 2), h2, shift,
        dilationCoeff_self]
      simp [dfac]
      field_simp
      ring
    · rw [dilationCoeff_self, dilationCoeff_of_lt (by omega), shift₂, shift, shift,
        dilationCoeff_self, dilationCoeff_of_lt (by omega)]
      field_simp
      ring
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hD := (dfac_pos (p + j)).ne'
    have h1 := dilationCoeff_eq (p + 1) j a
    have h2 := dilationCoeff_eq p j a
    have h3 := mul_shift p j a
    have h4 := sq_mul_shift₂ p j a
    rw [show p + 1 + 1 + j = p + j + 1 + 1 by omega, dfac_succ (p + j + 1), dfac_succ (p + j),
      dfac_succ (p + 1), show p + 1 + j + 2 = p + j + 3 by omega] at h1
    rw [show p + 1 + j = p + j + 1 by omega, dfac_succ (p + j)] at h2
    rw [dfac_succ (p + 1)] at h4
    have key := gen_rec (1 - a) p j
    rw [mul_assoc _ (a ^ 2), mul_sub (a ^ 2), h4, sq a, mul_assoc a a, h3, h1, h2]
    generalize (gen _ (p + j + 3) _).coeff j = t₁ at *
    generalize (gen _ (p + j + 2) _).coeff j = t₂ at *
    generalize (X ^ 2 * _ : ℝ[X]).coeff j = t₃ at *
    generalize (X * _ : ℝ[X]).coeff j = t₄ at *
    push_cast
    field_simp
    linear_combination a ^ j * dfac j * dfac (p + 1) * (1 - a) * (2 * (p + j) + 3) * key

private theorem X_sq_mul_q (k : ℕ) : X ^ 2 * normalizedBesselPolynomial k =
    C ((2 * k + 1) * (2 * k + 3) : ℝ) *
      (normalizedBesselPolynomial (k + 2) - normalizedBesselPolynomial (k + 1)) := by
  rw [q_succ_succ, add_sub_cancel_left, ← mul_assoc, ← C_mul, mul_one_div_cancel (by positivity),
    C_1, one_mul]

private theorem X_sq_mul_sum (n : ℕ) (a : ℝ) :
    X ^ 2 * ∑ j ∈ range (n + 1), C (dilationCoeff n j a) * normalizedBesselPolynomial j =
      ∑ j ∈ range (n + 3), C (shift₂ n a j - shift n a j) * normalizedBesselPolynomial j := by
  simp only [C_sub, sub_mul, sum_sub_distrib]
  rw [sum_range_succ' _ (n + 2), sum_range_succ' _ (n + 1), sum_range_succ' _ (n + 2),
    sum_range_succ _ (n + 1)]
  simp only [shift₂, shift, dilationCoeff_of_lt n.lt_succ_self, mul_zero, C_0, zero_mul, add_zero,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, X_sq_mul_q]
  simp only [C_mul]
  ring

private theorem comp_eq_sum (a : ℝ) (n : ℕ) : (normalizedBesselPolynomial n).comp (C a * X) =
    ∑ j ∈ range (n + 1), C (dilationCoeff n j a) * normalizedBesselPolynomial j := by
  induction n using Nat.twoStepInduction with
  | zero => simp [normalizedBesselPolynomial, dilationCoeff]
  | one =>
    simp [normalizedBesselPolynomial, dilationCoeff, sum_range_succ, Nat.factorial]
    ring
  | more n h0 h1 =>
    have h2 : ∑ j ∈ range (n + 2), C (dilationCoeff (n + 1) j a) * normalizedBesselPolynomial j =
        ∑ j ∈ range (n + 3), C (dilationCoeff (n + 1) j a) * normalizedBesselPolynomial j := by
      rw [sum_range_succ _ (n + 2), dilationCoeff_of_lt (n + 1).lt_succ_self]
      simp
    rw [q_succ_succ, add_comp, h1, C_mul_comp, mul_comp, h0, X_pow_comp, mul_pow, mul_assoc,
      X_sq_mul_sum, h2, ← C_pow, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [dilationCoeff_rec n j (by simp only [mem_range] at hj; omega), C_add, C_mul, C_mul]
    ring

/-- **Connection coefficients for a dilated Bessel polynomial.** For each integer $s \ge 0$ let
$$q_s(u) = \sum_{r=0}^{s} \frac{2^r s! \, (2s-r)!}{(2s)! \, (s-r)! \, r!} \, u^r,$$

which is $\frac{2^s s!}{(2s)!}$ times the classical Bessel polynomial of degree $s$ with its
coefficients in reverse order.

If $n \ge 0$ is an integer and $a \in [0, 1]$, then for every real $u$,
$$q_n(au) = \sum_{j=0}^{n} c_j^{(n)}(a) \, q_j(u).$$

The top coefficient is $c_n^{(n)}(a) = a^n$. For $0 \le j < n$, the coefficients are
$$c_j^{(n)}(a) = a^j \frac{\binom{n}{j}}{\binom{2n}{2j}}
\sum_{r=1}^{\min(n-j,j+1)} \binom{n+1}{j+1-r} \binom{n-j-1}{r-1} (1-a)^r.$$

These coefficients are nonnegative and their sum over $0 \le j \le n$ is $1$.

Source: Christian Berg and Christophe Vignat,
[*Linearization coefficients of Bessel polynomials and properties of Student
$t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27**
(2008), no. 1, 15–32. Locators in arXiv:math/0506458v1: (1)–(2), p. 1, for the normalization; (7)
and the remarks after (9), p. 2, for the expansion and unit sum; Theorem 2.1, pp. 3–4, for the
coefficient formula. -/
theorem normalizedBesselPolynomial_dilation (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∀ u : ℝ, (normalizedBesselPolynomial n).eval (a * u) =
      ∑ j ∈ range (n + 1), dilationCoeff n j a * (normalizedBesselPolynomial j).eval u) ∧
    (∀ j ≤ n, 0 ≤ dilationCoeff n j a) ∧
    ∑ j ∈ range (n + 1), dilationCoeff n j a = 1 := by
  have h (u : ℝ) : (normalizedBesselPolynomial n).eval (a * u) =
      ∑ j ∈ range (n + 1), dilationCoeff n j a * (normalizedBesselPolynomial j).eval u := by
    simpa [eval_finsetSum] using congrArg (eval u) (comp_eq_sum a n)
  refine ⟨h, fun j _ => ?_, ?_⟩
  · have h1 := sub_nonneg.2 ha.2
    have h0 := ha.1
    unfold dilationCoeff
    split_ifs <;> positivity
  · simpa [← coeff_zero_eq_eval_zero, coeff_q_zero] using (h 0).symm

end MathlibExt.BesselPolynomial
