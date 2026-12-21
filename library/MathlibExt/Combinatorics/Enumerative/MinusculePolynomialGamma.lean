/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm

/-!
# Gamma-positivity of the minuscule polynomials

For every natural number $n$, the type-A minuscule polynomial $N_n$ has nonnegative integer
coefficients in the gamma basis $x^k(1+x)^{n-2k}$, $0 \le k \le \lfloor n/2\rfloor$.
The proof uses Proposition 9 to expand $16xN_n(x^2)$ in powers of $1+x^2$ and $2x$.
It obtains $\gamma_{n,0} = 0$ and $\gamma_{n,k} = 4^{k-1}(2k)\binom{n+1}{2k+1}$ for $k>0$.
The same expansion covers the boundary case $n=0$ with zero coefficients.

## References

* Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of Type A*,
  Journal of Integer Sequences **28** (2025), Article 25.1.2, pp. 5–6, Corollary 8 and
  Proposition 9. https://cs.uwaterloo.ca/journals/JIS/VOL28/Zeng/zeng26.pdf
* `MetaMathlibExt.minusculePolynomialA_comp_sq` in
  `MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm` formalizes Proposition 9.
-/

namespace MetaMathlibExt

open Finset Polynomial

-- The signed sum of binomial expansions selects indices congruent to r modulo 2.
private theorem add_pow_parity {R : Type*} [CommRing R] (a b : R) (n r : ℕ) (hr : r < 2) :
    (a + b) ^ (n + r) + (-1) ^ r * (-a + b) ^ (n + r) =
      ∑ k ∈ range (n / 2 + 1),
        2 * (a ^ (2 * k + r) * b ^ (n - 2 * k) * ((n + r).choose (2 * k + r) : R)) := by
  let f (j : ℕ) := 2 * (a ^ j * b ^ (n + r - j) * ((n + r).choose j : R))
  calc
    _ = ∑ j ∈ (range (n + r + 1)).filter (fun j => j % 2 = r), f j := by
      rw [add_pow a b, add_pow (-a) b, mul_sum, ← sum_add_distrib, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      have hsign : (-a) ^ j = (-1 : R) ^ (j % 2) * a ^ j := by
        rw [← neg_one_mul a, mul_pow]
        congr 1
        calc
          (-1 : R) ^ j = (-1 : R) ^ (j % 2 + 2 * (j / 2)) := by congr 1; omega
          _ = _ := by simp [pow_add, pow_mul]
      rw [hsign]
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
        rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h <;>
        simp [f, h, two_mul]
    _ = _ := by
      symm
      refine sum_nbij' (fun k => 2 * k + r) (fun j => j / 2) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_range, mem_filter] at hk ⊢
        omega
      · intro j hj
        simp only [mem_range, mem_filter] at hj ⊢
        omega
      · intro k _
        omega
      · intro j hj
        simp only [mem_filter] at hj
        omega
      · intro k _
        simp only [f, Nat.add_sub_add_right]

/-- **Gamma-positivity of the minuscule polynomials.** For every natural number $n$ there are
non-negative integers $\gamma_{n,0}, \dots, \gamma_{n,\lfloor n/2 \rfloor}$ such that the type-A
minuscule polynomial $N_n$ satisfies
$N_n(x) = \sum_{k=0}^{\lfloor n/2 \rfloor} \gamma_{n,k}\, x^k (1 + x)^{n-2k}$.

For $n = 0$ this holds with every $\gamma_{0,k} = 0$, since $N_0 = 0$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Corollary 8. -/
public theorem minusculePolynomialA_gamma_positive (n : ℕ) :
    ∃ γ : ℕ → ℕ, minusculePolynomialA n =
      ∑ k ∈ Finset.range (n / 2 + 1), C (γ k : ℚ) * X ^ k * (1 + X) ^ (n - 2 * k) := by
  let γ (k : ℕ) := 4 ^ (k - 1) * (2 * k) * (n + 1).choose (2 * k + 1)
  refine ⟨γ, ?_⟩
  have hsq_ne : (X ^ 2 : ℚ[X]) ≠ C ((X ^ 2 : ℚ[X]).coeff 0) := by
    intro h
    have := congrArg natDegree h
    simp [natDegree_pow] at this
  have hcomp : Function.Injective (fun p : ℚ[X] => p.comp (X ^ 2)) := by
    intro p q hpq
    apply sub_eq_zero.mp
    have h : (p - q).comp (X ^ 2) = 0 := by simpa only [sub_comp] using sub_eq_zero.mpr hpq
    exact (comp_eq_zero_iff.mp h).resolve_right (fun h => hsq_ne h.2)
  apply hcomp
  have h16 : (C 16 * X : ℚ[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num)) X_ne_zero
  apply mul_left_cancel₀ h16
  have hplus : (1 + X : ℚ[X]) ^ 2 = 2 * X + (1 + X ^ 2) := by ring
  have hminus : (1 - X : ℚ[X]) ^ 2 = -(2 * X) + (1 + X ^ 2) := by ring
  have heven := add_pow_parity (2 * X : ℚ[X]) (1 + X ^ 2) n 0 (by decide)
  have hodd := add_pow_parity (2 * X : ℚ[X]) (1 + X ^ 2) n 1 (by decide)
  simp only [Nat.add_zero, pow_zero, one_mul] at heven
  simp only [pow_one, neg_one_mul, ← sub_eq_add_neg] at hodd
  rw [minusculePolynomialA_comp_sq, ← Nat.mul_succ 2 n, pow_mul, pow_mul, pow_mul, pow_mul,
    hplus, hminus, heven, hodd]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, add_comp, one_comp, X_comp,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hchoose := congrArg (Nat.cast : ℕ → ℚ[X]) (Nat.add_one_mul_choose_eq n (2 * k))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hchoose
  have hpow : (2 * X : ℚ[X]) ^ (2 * k) = 4 ^ k * (X ^ 2) ^ k := by
    rw [pow_mul, show (2 * X : ℚ[X]) ^ 2 = 4 * X ^ 2 by ring, mul_pow]
  have hγ : (16 : ℚ[X]) * (γ k : ℚ[X]) =
      4 * 4 ^ k * (2 * (k : ℚ[X])) * ((n + 1).choose (2 * k + 1) : ℚ[X]) := by
    cases k with
    | zero => simp [γ]
    | succ k =>
      simp only [γ, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
        Nat.cast_one]
      ring
  simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, pow_succ (2 * X) (2 * k), hpow]
  linear_combination
    4 * X * 4 ^ k * (X ^ 2) ^ k * (1 + X ^ 2) ^ (n - 2 * k) * hchoose -
      X * (X ^ 2) ^ k * (1 + X ^ 2) ^ (n - 2 * k) * hγ

end MetaMathlibExt
