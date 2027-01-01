/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Wiman
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The denominator recurrence for a rational generating function

For polynomials $A$ and $B$ over $\mathbb C$ with $B(0) \neq 0$, the Taylor coefficients $u_n$ of
$A/B$ at zero satisfy a linear recurrence with constant coefficients read off from the
denominator: writing $b_j$ for the coefficients of $B$, one has $\sum_j b_j u_{n-j} = 0$ for
every $n$ with $[z^n] A(z) = 0$, in particular for every $n > \deg A$.

## Main results

* `sum_coeff_mul_wimanTaylorCoefficient_div_eq_zero`: the denominator recurrence.

## Implementation notes

Near zero, multiplying $A/B$ by $B$ gives back $A$, so the two sides have the same $n$th derivative
at zero. By the Leibniz rule the left side is $n!\sum_i u_i b_{n-i}$, and the right side is $n!$
times the $n$th coefficient of $A$, which is zero once $n > \deg A$. Reversing the summation index
gives the recurrence. The coefficients are the Wiman Taylor coefficients of `MathlibExt`, the
$n$th derivative at zero divided by $n!$. They depend only on the function near zero, so its
values at the zeros of $B$, where the division is taken to be zero, play no role. Two private
helpers compute the iterated derivatives of a polynomial function, and their values at zero from
its coefficients.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IV.5.1,
  p. 255)][flajolet2009analytic]
-/

@[expose] public section

namespace Complex

open Polynomial Finset Filter Topology

-- The iterated derivatives of a polynomial function are the polynomial's iterated derivatives.
private theorem iteratedDeriv_eval_poly (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) = fun z => (derivative^[k] p).eval z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

-- At zero, the `k`th iterated derivative of a polynomial function is `k!` times its `k`th
-- coefficient.
private theorem iteratedDeriv_eval_poly_zero (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) 0 = (k.factorial : ℂ) * p.coeff k := by
  rw [iteratedDeriv_eval_poly]
  change (derivative^[k] p).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

/-- **Denominator recurrence for a rational generating function.** Let $A, B \in \mathbb C[z]$
be polynomials with $B(0) \neq 0$. Write $b_j = [z^j] B(z)$, let $d = \deg B$, and let $u_n$ be
the coefficient of $z^n$ in the expansion of $A(z)/B(z)$ at zero, that is, its $n$th derivative
at zero divided by $n!$. For every $n$ with $[z^n] A(z) = 0$,

$$\sum_{j=0}^{\min(d,n)} b_j\,u_{n-j} = 0.$$

The cited recurrence, for every integer $n > \deg A$, is the special case given by
`Polynomial.coeff_eq_zero_of_natDegree_lt` (here $\deg$ is the natural degree, with
$\deg 0 = 0$). The recurrence holds whether or not $A$ and $B$ are relatively prime and whether
or not $A \neq 0$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IV.5.1,
p. 255)][flajolet2009analytic]. -/
theorem sum_coeff_mul_wimanTaylorCoefficient_div_eq_zero {A B : ℂ[X]} (hB : B.eval 0 ≠ 0)
    {n : ℕ} (hn : A.coeff n = 0) :
    ∑ j ∈ range (min B.natDegree n + 1),
      B.coeff j * wimanTaylorCoefficient (fun z => A.eval z / B.eval z) (n - j) = 0 := by
  set f : ℂ → ℂ := fun z => A.eval z / B.eval z with hf
  have hBc : ContDiff ℂ n (fun z => B.eval z) := by
    simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℂ) B n
  have hAc : ContDiff ℂ n (fun z => A.eval z) := by
    simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℂ) A n
  have hfc : ContDiffAt ℂ n f 0 := hAc.contDiffAt.div hBc.contDiffAt hB
  -- Near zero, `f * B = A`.
  have hev : (f * fun z => B.eval z) =ᶠ[𝓝 0] fun z => A.eval z := by
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), B.eval z ≠ 0 :=
      (B.continuous.continuousAt (x := 0)).eventually_ne hB
    filter_upwards [hne] with z hz
    simp [hf, div_mul_cancel₀ _ hz]
  have hmul := iteratedDeriv_mul (n := n) hfc hBc.contDiffAt
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_eval_poly_zero, hn, mul_zero] at hmul
  -- `iteratedDeriv i f 0 = i! * u i`.
  have hu : ∀ i, iteratedDeriv i f 0 = (i.factorial : ℂ) * wimanTaylorCoefficient f i := by
    intro i
    rw [wimanTaylorCoefficient, mul_div_cancel₀]
    exact_mod_cast i.factorial_ne_zero
  have hsum : ∑ i ∈ range (n + 1), wimanTaylorCoefficient f i * B.coeff (n - i) = 0 := by
    have h2 : ∑ i ∈ range (n + 1), (n.choose i : ℂ) * iteratedDeriv i f 0 *
        iteratedDeriv (n - i) (fun z => B.eval z) 0 =
        (n.factorial : ℂ) * ∑ i ∈ range (n + 1), wimanTaylorCoefficient f i * B.coeff (n - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [hu, iteratedDeriv_eval_poly_zero]
      have hc : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
          (n.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
      linear_combination (wimanTaylorCoefficient f i * B.coeff (n - i)) * hc
    have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h3 := hmul.symm
    rw [h2] at h3
    exact (mul_eq_zero.mp h3).resolve_left hn0
  -- Reindex by `j = n - i`, and drop the indices above `deg B`, where `b_j = 0`.
  rw [← sum_range_reflect] at hsum
  have hsum' : ∑ j ∈ range (n + 1), B.coeff j * wimanTaylorCoefficient f (n - j) = 0 := by
    rw [← hsum]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega, mul_comm]
  rw [← hsum']
  refine sum_subset (range_mono (by omega)) fun j hj hj' => ?_
  have : B.natDegree < j := by
    simp only [mem_range] at hj hj'
    omega
  rw [coeff_eq_zero_of_natDegree_lt this, zero_mul]

end Complex
