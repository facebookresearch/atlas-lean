/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import MathlibExt.Algebra.Polynomial.Wronskian

/-!
# Normalized Hermite remainder for two equal rows

For a positive integer `n`, the Wronskian of the consecutive probabilists' Hermite
polynomials `He_n` and `He_{n+1}` agrees with the two-row `MetaMathlibExt.polynomialWronskian`
and is strictly positive (hence nonzero) at `0`.

## Main results

* `MetaMathlibExt.equalRowHermiteRemainder`: constructs the remainder polynomial
  `R = W(He_n, He_{n+1}) ∈ ℤ[X]` satisfying both Wronskian formulas and `R.eval 0 ≠ 0`.

## References

* [Codruţ Grosu and Corina Grosu, *The irreducibility of some Wronskian Hermite
  polynomials*, Indagationes Mathematicae (N.S.) 32 (2021), 456–497 (arXiv:2007.00065v1,
  Definition 1 and remainder convention, p. 2; §6, proofs of Lemmas 34 and 37,
  pp. 19 and 21)][grosu2021wronskian] (not read; unverified).
-/

open Polynomial
open scoped Nat

namespace MetaMathlibExt

public section

/-- **Normalized equal-row Hermite remainder.** For a positive integer $n$, the remainder
$R_{(n,n)}$ for the partition $(n,n)$ of $2n$ is a polynomial in $\mathbb Z[x]$ with
$R_{(n,n)}(0) \ne 0$. In the original variable $x$, with Vandermonde factor $1$ and no power
of $x$ removed, it is the Wronskian determinant of the probabilists' Hermite polynomials
$\mathrm{He}_n,\mathrm{He}_{n+1}$, namely
$\mathrm{He}_n\mathrm{He}'_{n+1}-\mathrm{He}'_n\mathrm{He}_{n+1}$ with formal derivatives.

The explicit evaluation showing $W(\mathrm{He}_n, \mathrm{He}_{n+1})(0) > 0$ from
`Polynomial.coeff_hermite_explicit` and `Polynomial.coeff_hermite_of_odd_add` is derived here.

Source: [Codruţ Grosu and Corina Grosu, *The irreducibility of some Wronskian Hermite
polynomials*, Indagationes Mathematicae (N.S.) 32 (2021), 456–497 (arXiv:2007.00065v1,
Definition 1 and remainder convention, p. 2; §6, proofs of Lemmas 34 and 37,
pp. 19 and 21)][grosu2021wronskian] (not read; unverified). -/
noncomputable def equalRowHermiteRemainder (n : ℕ+) :
    {R : ℤ[X] // R = polynomialWronskian ![hermite n, hermite ((n : ℕ) + 1)] ∧
      R = wronskian (hermite n) (hermite ((n : ℕ) + 1)) ∧ R.eval 0 ≠ 0} :=
  ⟨wronskian (hermite n) (hermite ((n : ℕ) + 1)), by
    rw [polynomialWronskian]
    change wronskian (hermite n) (hermite ((n : ℕ) + 1)) =
      (Matrix.of fun i j : Fin 2 =>
        (derivativeFinsupp (![hermite n, hermite ((n : ℕ) + 1)] i)) (j : ℕ)).det
    rw [Matrix.det_fin_two]
    simp [wronskian], rfl, by
    have heval : (wronskian (hermite n) (hermite ((n : ℕ) + 1))).eval 0 =
        (hermite n).coeff 0 * (hermite ((n : ℕ) + 1)).coeff 1 -
          (hermite n).coeff 1 * (hermite ((n : ℕ) + 1)).coeff 0 := by
      simp [wronskian, eval_sub, eval_mul, ← coeff_zero_eq_eval_zero, coeff_derivative]
    rw [heval]
    rcases Nat.even_or_odd (n : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : (n : ℕ) = 2 * k := by omega
      rw [hk']
      have hc0 : (hermite (2 * k)).coeff 0 = (-1 : ℤ) ^ k * (2 * k - 1)‼ := by
        simpa using coeff_hermite_explicit k 0
      have hc1 : (hermite (2 * k + 1)).coeff 1 =
          (-1 : ℤ) ^ k * (2 * k - 1)‼ * (2 * k + 1) := by
        simpa [Nat.choose_one_right] using coeff_hermite_explicit k 1
      have hz1 : (hermite (2 * k)).coeff 1 = 0 :=
        coeff_hermite_of_odd_add ⟨k, by omega⟩
      have hz0 : (hermite (2 * k + 1)).coeff 0 = 0 :=
        coeff_hermite_of_odd_add ⟨k, by omega⟩
      rw [hc0, hc1, hz1, hz0]
      have hsq : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hpos : (0 : ℤ) < (2 * k - 1)‼ := by
        exact_mod_cast Nat.doubleFactorial_pos (2 * k - 1)
      have hrew : ((-1 : ℤ) ^ k * (2 * k - 1)‼) *
            ((-1 : ℤ) ^ k * (2 * k - 1)‼ * (2 * k + 1)) - 0 * 0 =
          ((2 * k - 1)‼ : ℤ) ^ 2 * (2 * k + 1) := by
        calc ((-1 : ℤ) ^ k * (2 * k - 1)‼) *
              ((-1 : ℤ) ^ k * (2 * k - 1)‼ * (2 * k + 1)) - 0 * 0
            = ((-1 : ℤ) ^ k) ^ 2 * (((2 * k - 1)‼ : ℤ) ^ 2 * (2 * k + 1)) := by ring
          _ = ((2 * k - 1)‼ : ℤ) ^ 2 * (2 * k + 1) := by rw [hsq, one_mul]
      rw [hrew]
      exact (by positivity : (0 : ℤ) < ((2 * k - 1)‼ : ℤ) ^ 2 * (2 * k + 1)).ne'
    · rw [hk]
      have hz0 : (hermite (2 * k + 1)).coeff 0 = 0 :=
        coeff_hermite_of_odd_add ⟨k, by omega⟩
      have hc1 : (hermite (2 * k + 1)).coeff 1 =
          (-1 : ℤ) ^ k * (2 * k - 1)‼ * (2 * k + 1) := by
        simpa [Nat.choose_one_right] using coeff_hermite_explicit k 1
      have hz1 : (hermite (2 * k + 1 + 1)).coeff 1 = 0 :=
        coeff_hermite_of_odd_add ⟨k + 1, by omega⟩
      have hc0 : (hermite (2 * k + 1 + 1)).coeff 0 =
          (-1 : ℤ) ^ (k + 1) * (2 * (k + 1) - 1)‼ := by
        simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using
          coeff_hermite_explicit (k + 1) 0
      rw [hz0, hc1, hz1, hc0]
      have hsign : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k + 1) = -1 := by
        rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hpos1 : (0 : ℤ) < (2 * k - 1)‼ := by
        exact_mod_cast Nat.doubleFactorial_pos (2 * k - 1)
      have hpos2 : (0 : ℤ) < (2 * (k + 1) - 1)‼ := by
        exact_mod_cast Nat.doubleFactorial_pos (2 * (k + 1) - 1)
      have hrew : 0 * 0 - ((-1 : ℤ) ^ k * (2 * k - 1)‼ * (2 * k + 1)) *
            ((-1 : ℤ) ^ (k + 1) * (2 * (k + 1) - 1)‼) =
          ((2 * k - 1)‼ : ℤ) * (2 * k + 1) * (2 * (k + 1) - 1)‼ := by
        calc 0 * 0 - ((-1 : ℤ) ^ k * (2 * k - 1)‼ * (2 * k + 1)) *
              ((-1 : ℤ) ^ (k + 1) * (2 * (k + 1) - 1)‼)
            = -((-1 : ℤ) ^ k * (-1 : ℤ) ^ (k + 1)) *
                (((2 * k - 1)‼ : ℤ) * (2 * k + 1) * (2 * (k + 1) - 1)‼) := by ring
          _ = ((2 * k - 1)‼ : ℤ) * (2 * k + 1) * (2 * (k + 1) - 1)‼ := by
                rw [hsign]; ring
      rw [hrew]
      exact (by positivity :
        (0 : ℤ) < ((2 * k - 1)‼ : ℤ) * (2 * k + 1) * (2 * (k + 1) - 1)‼).ne'⟩

end

end MetaMathlibExt
