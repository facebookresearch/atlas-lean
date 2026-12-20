/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A quadratic family of Weil polynomials

An explicit conjugate pair gives roots of the required magnitude. Their quotient and its
conjugate have a rational, nonintegral sum, which rules out algebraic integrality of either.

## References

* K. Kedlaya, MIT 18.786, spring 2006, problem set 3, problem 9, p. 1,
  <https://kskedlaya.org/18.786/ps03.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial ComplexConjugate

private lemma trace_obstruction (p : ℕ) (hp : 1 < p) : ¬IsIntegral ℤ (((p : ℂ)⁻¹) - 2) := by
  intro h
  have hI : IsIntegral ℤ ((p : ℂ)⁻¹) := by
    have two : IsIntegral ℤ (2:ℂ) := isIntegral_algebraMap (x := (2:ℤ))
    simpa only [sub_add_cancel] using h.add two
  have hr : IsIntegral ℤ (p : ℚ)⁻¹ := (isIntegral_ratCast_iff (K := ℂ)).mp (by simpa using hI)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  change (z : ℚ) = (p:ℚ)⁻¹ at hz
  have pos : 0 < (p:ℚ) := by exact_mod_cast (by omega : 0 < p)
  have lt : (p:ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have h1 : 0 < z := by exact_mod_cast (hz ▸ inv_pos.mpr pos : (0:ℚ)<z)
  have h2 : z < 1 := by exact_mod_cast (hz ▸ lt : (z:ℚ)<1)
  omega

/-- **A quadratic Weil polynomial with nonintegral root quotients.**
For every prime $p$, the polynomial $X^2-X+p$ is the product of the two distinct complex
linear factors $X-\alpha$ and $X-\beta$. Both roots have absolute value $\sqrt p$.
Neither $\alpha/\beta$ nor $\beta/\alpha$ is integral over the integers.

Source: posed as an exercise in K. Kedlaya, MIT 18.786, spring 2006, problem set 3, problem 9, p. 1,
<https://kskedlaya.org/18.786/ps03.pdf>. The uniform family and proof for every prime,
without the exercise's cutoff of one hundred, are derived here. -/
public theorem quadratic_weil_nonintegral_ratios (p : ℕ) (hp : p.Prime) :
    ∃ a b : ℂ, (X^2-X+C (p : ℂ)) = (X-C a)*(X-C b) ∧ a ≠ b ∧
      ‖a‖ = Real.sqrt p ∧ ‖b‖ = Real.sqrt p ∧ ¬IsIntegral ℤ (a/b) ∧ ¬IsIntegral ℤ (b/a) := by
  let s := Real.sqrt (4*(p:ℝ)-1)
  let a : ℂ := ⟨1/2,s/2⟩
  let b := conj a
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : s^2 = 4*(p:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hsp : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hadd : a+b=1 := by apply Complex.ext <;> simp [a,b]; ring
  have hnorm : ‖a‖^2 = p := by
    rw [Complex.sq_norm,Complex.normSq_apply]; change 1/2*(1/2)+(s/2)*(s/2) = _
    linear_combination hs/4
  have hprod : a*b = p := by rw [Complex.mul_conj']; exact_mod_cast hnorm
  have hab : a ≠ b := by intro H; have hh := congrArg Complex.im H; simp [a,b] at hh; linarith
  have ha0 : a ≠ 0 := fun H ↦ by
    rw [H,zero_mul] at hprod; exact (Nat.cast_ne_zero.mpr hp.ne_zero) hprod.symm
  have hb0 : b ≠ 0 := fun H ↦ by
    rw [H,mul_zero] at hprod; exact (Nat.cast_ne_zero.mpr hp.ne_zero) hprod.symm
  have hr : (a/b)+(b/a) = (p:ℂ)⁻¹-2 := by
    rw [← hprod]; field_simp [ha0,hb0]; linear_combination (a+b+1)*hadd
  have ob : ¬IsIntegral ℤ (a/b) := by
    intro h; have H := map_isIntegral_int (starRingEnd ℂ) h
    have hh : IsIntegral ℤ (b/a) := by simpa [b,map_div₀] using H
    exact trace_obstruction p hp.one_lt (hr ▸ h.add hh)
  refine ⟨a,b,?_,hab,?_,?_,ob,?_⟩
  · have h := congrArg (C : ℂ →+* ℂ[X]) hadd; have h' := congrArg (C : ℂ →+* ℂ[X]) hprod
    simp only [map_add,map_one,map_mul,map_natCast] at h h'
    rw [map_natCast]; linear_combination X*h - h'
  · rw [← hnorm,Real.sqrt_sq (norm_nonneg _)]
  · rw [Complex.norm_conj,← hnorm,Real.sqrt_sq (norm_nonneg _)]
  · intro h; apply ob; simpa [b,map_div₀] using map_isIntegral_int (starRingEnd ℂ) h

end MathlibExt.NumberTheory
