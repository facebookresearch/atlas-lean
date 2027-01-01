/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coefficients of a Perron main term

For a natural number `n`, real `w > 0` and a complex function `g` analytic at one, the
Leibniz rule expresses the real part of the order-`n` derivative of `w^s g(s)` at one,
divided by `n!`, as `w` times an explicit polynomial in `log w`.
-/

namespace MetaMathlibExt

open Polynomial Complex

/-- **Polynomial of a Perron main term.** For a natural number $n$ and $g:\mathbb C\to\mathbb C$,
take the polynomial of degree at most $n$ with coefficient of $X^i$ for $0\le i\le n$ equal
to $\operatorname{Re}(\binom{n}{i}g^{(n-i)}(1)/n!)$, using iterated derivatives. -/
public noncomputable def perronPolynomial (n : ℕ) (g : ℂ → ℂ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (((n.choose i : ℂ) * iteratedDeriv (n - i) g 1 /
    n.factorial).re) * X ^ i

/-- **Evaluation of the Perron polynomial.** For $n$ a natural number, $w>0$ real and $g$
complex analytic at one, put $f(s)=w^s g(s)$. Then $\operatorname{Re}(f^{(n)}(1)/n!)$
equals $wP(\log w)$, where $P$ is the Perron polynomial for $n,g$. -/
public theorem re_iteratedDeriv_cpow_mul (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1)
    {w : ℝ} (hw : 0 < w) :
    (iteratedDeriv n (fun s => (w : ℂ) ^ s * g s) 1 / n.factorial).re =
      w * (perronPolynomial n g).eval (Real.log w) := by
  have he : (fun s : ℂ => (w : ℂ) ^ s * g s) =
      (fun s : ℂ => exp (↑(Real.log w) * s)) * g := by
    ext s
    rw [Pi.mul_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw.ne'), ofReal_log hw.le]
  rw [he, iteratedDeriv_mul (by fun_prop) hg.contDiffAt, div_eq_mul_inv, Finset.sum_mul, re_sum,
    perronPolynomial, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [iteratedDeriv_cexp_const_mul, mul_one, ← ofReal_exp, Real.exp_log hw,
    eval_mul, eval_C, eval_pow, eval_X]
  rw [show ∀ a b c d e : ℂ, a * (b * c) * d * e⁻¹ = c * (a * d / e * b) from by
    intros
    ring, ← ofReal_pow, re_ofReal_mul,
    mul_comm _ (↑(Real.log w ^ i) : ℂ), re_ofReal_mul, mul_comm (Real.log w ^ i)]

end MetaMathlibExt
