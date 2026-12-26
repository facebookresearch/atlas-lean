/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Reducing a trigonometric polynomial to a polynomial with zeros on the unit circle

The map `θ ↦ exp (I * θ)` omits zero. Removing the full power of `X` from the algebraic
polynomial leaves the norm on the unit circle unchanged. An actual zero of the original
trigonometric polynomial guarantees that the remaining polynomial has positive degree.

This supplies the hypotheses of the algebraic polynomial estimate.

## References

[E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (Theorem 1, (4))][saffSheilSmall1974].
-/

@[expose] public section

open Polynomial

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted

/-- The trigonometric polynomial `f(θ) = ∑_{k=0}^n c_k e^{ikθ}`, as a function of complex `θ`. -/
noncomputable def trigPoly (n : ℕ) (c : ℕ → ℂ) (θ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), c k * Complex.exp (Complex.I * k * θ)

/-- Suppose a trigonometric polynomial has a complex zero, every zero is real and its
modulus attains one on the interval from zero to two pi. Removing the full power of
`X` gives a nonzero polynomial of positive degree with nonzero constant term and all
roots on the unit circle. The two moduli agree at every real angle. Derived here by
lifting nonzero polynomial roots through the complex exponential. -/
lemma exists_polynomial (n : ℕ) (c : ℕ → ℂ) (hzero : ∃ θ : ℂ, trigPoly n c θ = 0)
    (hreal : ∀ θ : ℂ, trigPoly n c θ = 0 → θ.im = 0)
    (hreach : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ = 1) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ Q.eval 0 ≠ 0 ∧ 0 < Q.natDegree ∧
      (∀ z : ℂ, Q.eval z = 0 → ‖z‖ = 1) ∧
      (∀ θ : ℝ, ‖trigPoly n c θ‖ = ‖Q.eval (Complex.exp (Complex.I * θ))‖) := by
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C (c k) * X ^ k
  have heval (θ : ℂ) : trigPoly n c θ = P.eval (Complex.exp (Complex.I * θ)) := by
    simp only [trigPoly, P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm Complex.I (k : ℂ), mul_assoc, Complex.exp_nat_mul]
  have hp : P ≠ 0 := by
    obtain ⟨t, _, ht⟩ := hreach
    intro h
    simp [heval, h] at ht
  obtain ⟨Q, hfac, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp 0
  have hq0 : Q.eval 0 ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hq : Q ≠ 0 := by
    intro h
    exact hq0 (by rw [h, eval_zero])
  have hf (θ : ℂ) : trigPoly n c θ =
      Complex.exp (Complex.I * θ) ^ P.rootMultiplicity 0 *
        Q.eval (Complex.exp (Complex.I * θ)) := by
    conv_lhs => rw [heval, hfac, map_zero, sub_zero, eval_mul, eval_pow, eval_X]
  refine ⟨Q, hq, hq0, ?_, ?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := hzero
    rw [hf] at hθ
    have hr := (mul_eq_zero.mp hθ).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
    exact natDegree_pos_of_eval₂_root hq (RingHom.id ℂ) (z := Complex.exp (Complex.I * θ))
      hr (fun _ h => h)
  · intro z hz
    have hn : z ≠ 0 := fun h => hq0 (h ▸ hz)
    let θ := -Complex.I * Complex.log z
    have ht : Complex.exp (Complex.I * θ) = z := by
      dsimp only [θ]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hn]
    have hi := hreal θ (by rw [hf, ht, hz, mul_zero])
    calc
      ‖z‖ = ‖Complex.exp (Complex.I * θ)‖ := congrArg norm ht.symm
      _ = 1 := by rw [mul_comm, Complex.norm_exp_mul_I, hi, neg_zero, Real.exp_zero]
  · intro θ
    rw [hf, norm_mul, norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow, one_mul]

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted
