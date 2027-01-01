/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Minuscule polynomials of type A

We define the type-A minuscule polynomials $N_n$ and prove two results of Ding and Zeng. The first
is the binomial closed form, the identity
$16x\, N_n(x^2) = 2(n+1)x \bigl((1+x)^{2n} + (1-x)^{2n}\bigr) -
\bigl((1+x)^{2n+2} - (1-x)^{2n+2}\bigr)$ of polynomials with rational coefficients, for every
natural number $n$. The proof splits both binomial expansions into their even and odd powers and
compares the coefficients of $x^{2k+1}$. The second is the formula for the exponential generating
function of the numbers $N_n(x^2)$ at real numbers $x \ne 0$ and $z$, which follows by evaluating
the closed form at $x$.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- **Type-A minuscule polynomial.** For a natural number $n$, the type-A minuscule polynomial
$N_n(x)$ is the polynomial with rational coefficients
$$N_n(x) = \frac{1}{4n + 2} \sum_{k=1}^{n-1} k (n - k) \binom{2n + 2}{2k + 1} x^k.$$
For $n = 0$ the sum is empty, so $N_0 = 0$.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of
Type A*, Journal of Integer Sequences 28 (2025), Article 25.1.2, definition (1.1)
(arXiv:2308.16782v3, equation (1.1)). -/
public noncomputable def minusculePolynomialA (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Icc 1 (n - 1),
    C ((k : ℚ) * ((n : ℚ) - k) * ((2 * n + 2).choose (2 * k + 1) : ℚ) / (4 * n + 2)) * X ^ k

/-- **The minuscule polynomial $N_1$ vanishes.** The type-A minuscule polynomial $N_1(x)$ is the
zero polynomial.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, table of `N_n(x)` after (1.1). -/
public theorem minusculePolynomialA_one : minusculePolynomialA 1 = 0 := by
  simp [minusculePolynomialA]

/-- **The minuscule polynomial $N_2$.** The type-A minuscule polynomial $N_2(x)$ equals $2x$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, table of `N_n(x)` after (1.1). -/
public theorem minusculePolynomialA_two : minusculePolynomialA 2 = C 2 * X := by
  simp [minusculePolynomialA, Nat.choose]
  norm_num

/-- **The minuscule polynomial $N_3$.** The type-A minuscule polynomial $N_3(x)$ equals
$8x + 8x^2$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, table of `N_n(x)` after (1.1). -/
public theorem minusculePolynomialA_three :
    minusculePolynomialA 3 = C 8 * X + C 8 * X ^ 2 := by
  rw [minusculePolynomialA, show Finset.Icc 1 (3 - 1) = {1, 2} by decide]
  simp [Nat.choose]
  norm_num

namespace minusculePolynomialA_comp_sq

open Finset

/-- Split a binomial expansion into its even and odd powers. -/
private theorem binomial_parts {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 + x) ^ (2 * n) =
      (∑ k ∈ range (n + 1), (x ^ 2) ^ k * ((2 * n).choose (2 * k) : R)) +
      x * ∑ k ∈ range n, (x ^ 2) ^ k * ((2 * n).choose (2 * k + 1) : R) := by
  have split (f : ℕ → R) (m : ℕ) :
      ∑ j ∈ range (2 * m + 1), f j =
        (∑ k ∈ range (m + 1), f (2 * k)) + ∑ k ∈ range m, f (2 * k + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_succ _ (2 * m + 2), sum_range_succ _ (2 * m + 1), ih,
        sum_range_succ _ (m + 1), sum_range_succ (fun k => f (2 * k + 1)) m, Nat.mul_succ]
      ring
  rw [add_comm 1 x, add_pow, split, mul_sum]
  simp only [one_pow, mul_one, pow_succ x (2 * _), pow_mul, mul_assoc, mul_left_comm]

/-- For natural numbers `k ≤ n`, the two binomial rows of the expansion give the defining
coefficient of the polynomial. -/
private theorem binomial_coeff (n k : ℕ) (hk : k ≤ n) :
    16 * ((k : ℚ) * (n - k) * (2 * n + 2).choose (2 * k + 1) / (4 * n + 2)) =
      4 * (n + 1) * (2 * n).choose (2 * k) - 2 * (2 * n + 2).choose (2 * k + 1) := by
  have h : (2 * n + 2).choose (2 * k + 1) * (2 * k + 1) * (2 * n + 1 - 2 * k) =
      (2 * n + 2) * ((2 * n).choose (2 * k) * (2 * n + 1)) := by
    rw [← Nat.add_one_mul_choose_eq (2 * n + 1) (2 * k), Nat.mul_assoc,
      ← Nat.choose_mul_succ_eq]
  have hrat := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast [Nat.cast_sub (by omega : 2 * k ≤ 2 * n + 1)] at hrat
  field_simp
  linear_combination 4 * hrat

end minusculePolynomialA_comp_sq

open minusculePolynomialA_comp_sq in
/-- **Binomial closed form of the minuscule polynomials.** For every natural number $n$, the
type-A minuscule polynomial $N_n$ satisfies the identity of polynomials with rational
coefficients
$16x\, N_n(x^2) = 2(n+1)x \bigl((1+x)^{2n} + (1-x)^{2n}\bigr) -
\bigl((1+x)^{2n+2} - (1-x)^{2n+2}\bigr)$.

Dividing by $16x$ gives $N_n(x^2) = \frac{n+1}{8} \bigl((1+x)^{2n} + (1-x)^{2n}\bigr) -
\frac{1}{16x} \bigl((1+x)^{2n+2} - (1-x)^{2n+2}\bigr)$; both sides vanish at $n = 0$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Proposition 9. -/
public theorem minusculePolynomialA_comp_sq (n : ℕ) :
    C 16 * X * (minusculePolynomialA n).comp (X ^ 2) =
      C (2 * ((n : ℚ) + 1)) * X * ((1 + X) ^ (2 * n) + (1 - X) ^ (2 * n)) -
        ((1 + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2)) := by
  have comp_sum : (minusculePolynomialA n).comp (X ^ 2) =
      ∑ k ∈ Finset.range (n + 1),
        C ((k : ℚ) * (n - k) * (2 * n + 2).choose (2 * k + 1) / (4 * n + 2)) * (X ^ 2) ^ k := by
    rw [minusculePolynomialA, Polynomial.sum_comp]
    simp only [mul_comp, C_comp, X_pow_comp]
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro k hk hout
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      rcases (by omega : k = 0 ∨ k = n) with rfl | rfl <;> simp
  have even_part : ((1 : ℚ[X]) + X) ^ (2 * n) + (1 - X) ^ (2 * n) =
      2 * ∑ k ∈ Finset.range (n + 1), (X ^ 2) ^ k * ((2 * n).choose (2 * k) : ℚ[X]) := by
    rw [sub_eq_add_neg, binomial_parts X, binomial_parts (-X), neg_sq]
    ring
  have odd_part : ((1 : ℚ[X]) + X) ^ (2 * n + 2) - (1 - X) ^ (2 * n + 2) =
      2 * X * ∑ k ∈ Finset.range (n + 1),
        (X ^ 2) ^ k * ((2 * n + 2).choose (2 * k + 1) : ℚ[X]) := by
    rw [sub_eq_add_neg 1 X, show 2 * n + 2 = 2 * (n + 1) by ring, binomial_parts X,
      binomial_parts (-X), neg_sq]
    ring
  rw [comp_sum, even_part, odd_part]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := congrArg C (binomial_coeff n k (by simpa [Nat.lt_succ_iff] using hk))
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_natCast] at h ⊢
  linear_combination X * (X ^ 2) ^ k * h

namespace minusculePolynomialA_egf

open Finset

private theorem evaluated (x : ℝ) (n : ℕ) :
    16 * x * aeval (x ^ 2) (minusculePolynomialA n) =
      2 * (n + 1) * x * ((1 + x) ^ (2 * n) + (1 - x) ^ (2 * n)) -
        ((1 + x) ^ (2 * (n + 1)) - (1 - x) ^ (2 * (n + 1))) := by
  simpa [aeval_comp, Nat.mul_succ] using congrArg (aeval x) (minusculePolynomialA_comp_sq n)

private theorem hasSum_affine_exp (a b t : ℝ) :
    HasSum (fun n : ℕ => (a * n + b) * (t ^ n / n.factorial))
      ((a * t + b) * Real.exp t) := by
  have hexp : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hweighted : HasSum (fun n : ℕ => n * (t ^ n / n.factorial)) (t * Real.exp t) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (hexp.mul_left t).congr_fun fun n => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    field_simp
  convert (hweighted.mul_left a).add (hexp.mul_left b) using 1
  · funext n
    ring
  · ring

end minusculePolynomialA_egf

/-- **Exponential generating function of the minuscule polynomials.** For all real numbers $x$
and $z$ with $x \ne 0$, the series $\sum_{n \ge 0} N_n(x^2)\, z^n / n!$ built from the type-A
minuscule polynomials $N_n$ has sum
$\frac{2x(1+x)^2 z - 1 - x^2}{16x} e^{(1+x)^2 z} +
\frac{2x(1-x)^2 z + 1 + x^2}{16x} e^{(1-x)^2 z}$.

The sum starts at $n = 0$, where $N_0 = 0$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Proposition 10. -/
public theorem minusculePolynomialA_egf (x z : ℝ) (hx : x ≠ 0) :
    HasSum (fun n : ℕ => aeval (x ^ 2) (minusculePolynomialA n) * z ^ n / n.factorial)
      ((2 * x * (1 + x) ^ 2 * z - 1 - x ^ 2) / (16 * x) * Real.exp ((1 + x) ^ 2 * z) +
        (2 * x * (1 - x) ^ 2 * z + 1 + x ^ 2) / (16 * x) * Real.exp ((1 - x) ^ 2 * z)) := by
  have hplus := minusculePolynomialA_egf.hasSum_affine_exp (2 * x) (-1 - x ^ 2)
    ((1 + x) ^ 2 * z)
  have hminus := minusculePolynomialA_egf.hasSum_affine_exp (2 * x) (1 + x ^ 2)
    ((1 - x) ^ 2 * z)
  convert ((hplus.add hminus).div_const (16 * x)).congr_fun (g := fun n : ℕ =>
    aeval (x ^ 2) (minusculePolynomialA n) * z ^ n / n.factorial) ?_ using 1
  · ring
  · intro n
    have h := minusculePolynomialA_egf.evaluated x n
    simp only [pow_mul, pow_succ ((1 + x) ^ 2), pow_succ ((1 - x) ^ 2)] at h
    simp only [mul_pow]
    field_simp [hx]
    linear_combination z ^ n * h

end

end MetaMathlibExt
