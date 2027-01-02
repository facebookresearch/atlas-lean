/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import MathlibExt.Analysis.SpecialFunctions.JacobiPolynomial
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Orthogonality of shifted Legendre polynomials

This module proves `MetaMathlibExt.shiftedLegendre_orthogonality`: orthogonality against
polynomials of smaller degree, the squared norm, and the product integral for all indices.
The proof specializes the shifted Jacobi results and uses the span of a polynomial sequence.

## Main results

* `MetaMathlibExt.shiftedLegendre_orthogonality`

## References

F. Beukers, "A note on the irrationality of $\zeta(2)$ and $\zeta(3)$", *Bulletin of
the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269
(https://doi.org/10.1112/blms/11.3.268); G. Szegő, *Orthogonal Polynomials*, 4th ed., American
Mathematical Society Colloquium Publications 23, 1975, §4.3, equation (4.3.3).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Polynomial

namespace MetaMathlibExt

private lemma integral_ne (m n : ℕ) (hmn : m ≠ n) :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval x *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x = 0 := by
  simpa only [shiftedJacobi_one_one, sub_self, Real.rpow_zero, mul_one] using
    integral_shiftedJacobi_mul_shiftedJacobi (a := 1) (b := 1) zero_lt_one zero_lt_one hmn

private lemma integral_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x ^ 2 =
      1 / (2 * (n : ℝ) + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [shiftedJacobi_one_one, sub_self, Real.rpow_zero, mul_one,
      Real.Gamma_one, Nat.cast_zero, mul_zero, zero_add, one_mul, one_div,
      show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, inv_one] using
      integral_shiftedJacobi_zero_sq (a := 1) (b := 1) zero_lt_one zero_lt_one
  · have h := integral_shiftedJacobi_sq (a := 1) (b := 1) zero_lt_one zero_lt_one hn
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have he : (n : ℝ) + 1 + 1 - 1 = n + 1 := by ring
    have he' : 2 * (n : ℝ) + 1 + 1 - 1 = 2 * n + 1 := by ring
    simp only [shiftedJacobi_one_one, sub_self, Real.rpow_zero, mul_one,
      Real.Gamma_one, one_pow, he, he', Real.Gamma_nat_eq_factorial] at h
    rw [h]
    field_simp

private lemma integral_lower (n : ℕ) (Q : ℝ[X]) (hQ : Q.degree < n) :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * Q.eval x = 0 := by
  let S : Polynomial.Sequence ℝ :=
    ⟨fun k => (shiftedLegendre k).map (Int.castRingHom ℝ), fun k => by
      rw [degree_map_eq_of_injective (Int.cast_injective), degree_shiftedLegendre]⟩
  have hspan : Q ∈ Submodule.span ℝ (S '' Set.Iio n) := by
    rw [S.span_degreeLT (fun k _ => isUnit_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr (S.ne_zero k))), mem_degreeLT]
    exact hQ
  have hi (p : ℝ[X]) : IntervalIntegrable (fun x => (S n).eval x * p.eval x) volume 0 1 := by
    simpa only [eval_mul, sub_self, Real.rpow_zero, mul_one] using
      intervalIntegrable_eval_mul_weight (a := 1) (b := 1) zero_lt_one zero_lt_one (S n * p)
  change ∫ x in (0 : ℝ)..1, (S n).eval x * Q.eval x = 0
  clear hQ
  induction hspan using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, hk, rfl⟩ := hp
    exact integral_ne n k (ne_of_gt hk)
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [eval_add, mul_add]
    rw [intervalIntegral.integral_add (hi p) (hi q), hp, hq, add_zero]
  | smul a p _ hp =>
    simp only [smul_eq_C_mul, eval_mul, eval_C]
    simp_rw [mul_left_comm ((S n).eval _) a]
    rw [intervalIntegral.integral_const_mul, hp, mul_zero]

/-- **Orthogonality and $L^2$-norm of the shifted Legendre polynomials.** For every natural
number $n$, the $n$-th shifted Legendre polynomial $P_n$ (Mathlib's `Polynomial.shiftedLegendre`,
read as a real polynomial) is orthogonal on $[0, 1]$ to every real polynomial $Q$ of degree
strictly less than $n$:
$$ \int_0^1 P_n(x)\, Q(x)\, dx = 0, $$
and its squared $L^2([0, 1])$-norm is
$$ \int_0^1 P_n(x)^2\, dx = \frac{1}{2n + 1}. $$
In particular, $\int_0^1 P_m(x)\, P_n(x)\, dx = \frac{\delta_{m,n}}{2n+1}$ for all
$m, n \in \mathbb{N}$. The degree hypothesis is Mathlib's `Polynomial.degree`, so at $n = 0$
only $Q = 0$ satisfies it. The Kronecker $\delta_{m,n}$ is stated as an `if`.

Sources: F. Beukers, "A note on the irrationality of $\zeta(2)$ and $\zeta(3)$", *Bulletin of
the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269
(https://doi.org/10.1112/blms/11.3.268); G. Szegő, *Orthogonal Polynomials*, 4th ed., American
Mathematical Society Colloquium Publications 23, 1975, §4.3, equation (4.3.3). -/
public theorem shiftedLegendre_orthogonality (n : ℕ) :
    (∀ Q : ℝ[X], Q.degree < n →
      ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * Q.eval x = 0) ∧
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x ^ 2 =
      1 / (2 * (n : ℝ) + 1) ∧
    ∀ m : ℕ, ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval x *
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
        if m = n then 1 / (2 * (n : ℝ) + 1) else 0
    := by
  refine ⟨integral_lower n, integral_sq n, ?_⟩
  intro m
  by_cases hmn : m = n
  · subst m
    simpa [pow_two] using integral_sq n
  · simpa only [ite_eq_right hmn] using integral_ne m n hmn

end MetaMathlibExt
