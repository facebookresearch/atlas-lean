/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Entire solutions outside the Briot–Bouquet class W

The third-order equation $y''' = y$ has an entire solution outside class $W$: it is neither
rational, doubly periodic, nor rational in an exponential. Thus even for $n \ge 1$ and a
nonzero polynomial $F$ in two variables, the equation $F(y^{(n)}, y) = 0$ does not force
its entire solutions to belong to $W$.

The question in Hayman–Lingham Problem 1.36 concerns meromorphic solutions. Here, following its
Update 1.36, “a rational function of exponentials” means a rational function of a single
exponential $e^{az}$ with $a \ne 0$, as in Eremenko–Liao–Ng's class $W$. The formal claim concerns
entire solutions (a subclass of meromorphic solutions), derivative order $n \ge 1$, and a
nonzero polynomial $F$. Identities involving a quotient are required only where its denominator
is nonzero. This is the reading of UnsolvedMath record `UM-02301036` (`AMR-022-1036`),
`ulamai/UnsolvedMath` v1.8.0, CC BY 4.0.

## References

* Walter K. Hayman and Eleanor F. Lingham, *Research Problems in Function Theory*, Fiftieth
  Anniversary Edition, Springer Cham (2019), Problem and Update 1.36 (A. Eremenko).
  https://doi.org/10.1007/978-3-030-25165-9
* Alexandre E. Eremenko, Liangwen Liao and Tuen Wai Ng, *Meromorphic solutions of higher order
  Briot–Bouquet differential equations*, Mathematical Proceedings of the Cambridge Philosophical
  Society **146** (2009), no. 1, 197–206, the counterexample following Theorem 1 in §1.
  https://doi.org/10.1017/S030500410800176X
-/

namespace MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted

@[expose] public section

/-- The class `W` of Eremenko–Liao–Ng, for an entire function `y`: `y` is doubly periodic
(two `ℝ`-linearly independent periods), or a rational function `P/Q`, or `R(e^{az})` for a
rational `R = P/Q` and `a ≠ 0`; the identities are required away from the (finitely many, resp.
discrete) zeros of the denominator. -/
def IsInClassW (y : ℂ → ℂ) : Prop :=
  (∃ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] ∧ ∀ z, y (z + ω₁) = y z ∧ y (z + ω₂) = y z) ∨
    (∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z, Q.eval z ≠ 0 → y z = P.eval z / Q.eval z) ∨
    ∃ a : ℂ, a ≠ 0 ∧ ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z, Q.eval (Complex.exp (a * z)) ≠ 0 →
      y z = P.eval (Complex.exp (a * z)) / Q.eval (Complex.exp (a * z))

/-- **Rational functions belong to class W.** A function agreeing with `P/Q` away from the
zeros of a nonzero denominator polynomial `Q` belongs to class W. -/
theorem IsInClassW.of_rational {y : ℂ → ℂ} (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (h : ∀ z, Q.eval z ≠ 0 → y z = P.eval z / Q.eval z) : IsInClassW y :=
  Or.inr (Or.inl ⟨P, Q, hQ, h⟩)

/-- **Doubly periodic functions belong to class W.** A pair of complex periods linearly
independent over `ℝ` witnesses membership in class W. -/
theorem IsInClassW.of_periods {y : ℂ → ℂ} (ω₁ ω₂ : ℂ) (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (h₁ : ∀ z, y (z + ω₁) = y z) (h₂ : ∀ z, y (z + ω₂) = y z) : IsInClassW y :=
  Or.inl ⟨ω₁, ω₂, hω, fun z => ⟨h₁ z, h₂ z⟩⟩

/-- **Rational functions of one exponential belong to class W.** For `a ≠ 0` and a nonzero
polynomial `Q`, agreement with `P(exp (a * z)) / Q(exp (a * z))` wherever the denominator
is nonzero witnesses membership in class W. -/
theorem IsInClassW.of_rational_exp {y : ℂ → ℂ} (a : ℂ) (ha : a ≠ 0)
    (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (h : ∀ z, Q.eval (Complex.exp (a * z)) ≠ 0 →
      y z = P.eval (Complex.exp (a * z)) / Q.eval (Complex.exp (a * z))) : IsInClassW y :=
  Or.inr (Or.inr ⟨a, ha, P, Q, hQ, h⟩)

/-- Eremenko's question (Hayman–Lingham Problem 1.36), for entire solutions: for every `n ≥ 1` and
every nonzero polynomial `F` in two variables, every entire solution `y` of `F(y⁽ⁿ⁾, y) = 0` is an
elliptic function, a rational function of an exponential, or a rational function (class `W`). -/
def entireSolutionsInClassW : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin 2) ℂ, F ≠ 0 → ∀ y : ℂ → ℂ, Differentiable ℂ y →
    (∀ z, MvPolynomial.eval ![iteratedDeriv n y z, y z] F = 0) → IsInClassW y

end

open Complex Filter Set
open scoped Real Topology

private noncomputable def omega : ℂ := exp ((↑(2 * Real.pi / 3) : ℂ) * I)

private theorem omega_cube : omega ^ 3 = 1 := by
  rw [omega, ← exp_nat_mul, Nat.cast_ofNat]
  convert exp_two_pi_mul_I using 2
  push_cast
  ring

private theorem omega_im_ne_zero : omega.im ≠ 0 := by
  rw [omega, exp_ofReal_mul_I_im]
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'

private theorem one_sub_omega_ne_zero : 1 - omega ≠ 0 := by
  intro h
  have him := congrArg Complex.im (sub_eq_zero.mp h)
  exact omega_im_ne_zero (by simpa using him.symm)

private noncomputable def witness (z : ℂ) : ℂ := exp z + exp (omega * z)

private theorem witness_analytic : AnalyticOnNhd ℂ witness univ := by
  intro z _
  exact analyticAt_cexp.add ((analyticAt_const.mul analyticAt_id).cexp)

private theorem witness_zero : witness 0 = 2 := by
  norm_num [witness]

private theorem witness_eq_zero_iff (z : ℂ) :
    witness z = 0 ↔ exp ((1 - omega) * z) = -1 := by
  rw [witness, sub_mul, one_mul, exp_sub, div_eq_iff (exp_ne_zero _), neg_one_mul,
    add_eq_zero_iff_eq_neg]

private theorem witness_period_eq_zero {T : ℂ} (hT : Function.Periodic witness T) : T = 0 := by
  -- Periodicity preserves both the value at zero and a zero of the sum.
  let z := (π * I) / (1 - omega)
  have hz : (1 - omega) * z = π * I := mul_div_cancel₀ _ one_sub_omega_ne_zero
  have hwz : witness z = 0 := (witness_eq_zero_iff z).2 (by rw [hz, exp_pi_mul_I])
  have h := (witness_eq_zero_iff (z + T)).1 ((hT z).trans hwz)
  rw [mul_add, hz, exp_add, exp_pi_mul_I, neg_one_mul, neg_inj] at h
  rw [sub_mul, one_mul, exp_sub, div_eq_one_iff_eq (exp_ne_zero _)] at h
  have hv : witness T = 2 := by simpa only [zero_add, witness_zero] using hT 0
  have h₁ : exp T = 1 := by
    rw [witness, ← h] at hv
    linear_combination hv / 2
  have h₂ : exp (omega * T) = 1 := h.symm.trans h₁
  have hre {w : ℂ} (hw : exp w = 1) : w.re = 0 :=
    (norm_exp_eq_iff_re_eq (y := 0)).1 (by rw [hw, exp_zero])
  have hTre := hre h₁
  have hTim := hre h₂
  rw [mul_re, hTre, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hTim
  exact Complex.ext hTre (hTim.resolve_left omega_im_ne_zero)

private theorem witness_infinite_zeros : Set.Infinite {z | witness z = 0} := by
  let z (k : ℤ) : ℂ := (π * I + k * (2 * π * I)) / (1 - omega)
  have hstep : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (f := z) ?_)
  · rintro _ ⟨k, rfl⟩
    apply (witness_eq_zero_iff _).2
    rw [show (1 - omega) * z k = π * I + k * (2 * π * I) from
      mul_div_cancel₀ _ one_sub_omega_ne_zero]
    rw [exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one]
  · intro j k hjk
    have hm : (j : ℂ) * (2 * π * I) = (k : ℂ) * (2 * π * I) :=
      add_left_cancel ((div_left_inj₀ one_sub_omega_ne_zero).mp hjk)
    exact Int.cast_injective (mul_right_cancel₀ hstep hm)

private theorem witness_not_rational (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (h : ∀ z, Q.eval z ≠ 0 → witness z = P.eval z / Q.eval z) : False := by
  -- Each zero of the witness is a root of at least one of the two polynomials.
  have hPQ : P * Q = 0 := by
    apply (P * Q).eq_zero_of_infinite_isRoot (witness_infinite_zeros.mono ?_)
    intro z hz
    change (P * Q).eval z = 0
    rw [Polynomial.eval_mul, mul_eq_zero]
    by_cases hQz : Q.eval z = 0
    · exact Or.inr hQz
    · exact Or.inl ((div_eq_zero_iff.mp ((h z hQz).symm.trans hz)).resolve_right hQz)
  have hP : P = 0 := (mul_eq_zero.mp hPQ).resolve_right hQ
  obtain ⟨z, hz⟩ := (Q.eventually_eval_ne_zero_cofinite hQ).exists
  have hne : ∀ᶠ x in 𝓝 z, Q.eval x ≠ 0 := Q.continuous.continuousAt.eventually_ne hz
  have hloc : witness =ᶠ[𝓝 z] (0 : ℂ → ℂ) := hne.mono fun x hx => by
    simpa [hP] using h x hx
  have heq := witness_analytic.eq_of_eventuallyEq analyticOnNhd_const hloc
  have h0 : witness 0 = 0 := congrFun heq 0
  rw [witness_zero] at h0
  exact two_ne_zero h0

private theorem witness_not_rational_in_exp (a : ℂ) (ha : a ≠ 0) (P Q : Polynomial ℂ)
    (hQ : Q ≠ 0)
    (h : ∀ z, Q.eval (exp (a * z)) ≠ 0 →
      witness z = P.eval (exp (a * z)) / Q.eval (exp (a * z))) : False := by
  let T : ℂ := (2 * π * I) / a
  have hT : T ≠ 0 := by simp [T, Real.pi_ne_zero, ha]
  have hexp (z : ℂ) : exp (a * (z + T)) = exp (a * z) := by
    have hmul : a * T = 2 * π * I := mul_div_cancel₀ _ ha
    rw [mul_add, hmul, exp_add, exp_two_pi_mul_I, mul_one]
  -- A nonzero polynomial cannot vanish at every nonzero argument of `exp`.
  have hXQ : Polynomial.X * Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ
  obtain ⟨w, hw⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hXQ).exists
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hw
  let z := log w / a
  have hz : Q.eval (exp (a * z)) ≠ 0 := by
    rw [show a * z = log w from mul_div_cancel₀ _ ha, exp_log hw.1]
    exact hw.2
  have hc : Continuous (fun x => Q.eval (exp (a * x))) :=
    Q.continuous.comp (continuous_exp.comp (continuous_const.mul continuous_id))
  have hloc : (fun x => witness (x + T)) =ᶠ[𝓝 z] witness :=
    ((hc.continuousAt (x := z)).eventually_ne hz).mono fun x hx => by
      change witness (x + T) = witness x
      rw [h (x + T) (by simpa only [hexp] using hx), hexp, h x hx]
  have hshift : AnalyticOnNhd ℂ (fun x => witness (x + T)) univ := by
    intro x _
    simpa only [sub_neg_eq_add, add_neg_cancel_right] using
      (witness_analytic (x + T) (mem_univ _)).comp_sub (-T)
  exact hT (witness_period_eq_zero (congrFun (hshift.eq_of_eventuallyEq witness_analytic hloc)))

/--
Resolved false: Eremenko, Liao and Ng note that `y‴ = y` (`n = 3`, `F = X₀ - X₁`) has solutions
outside `W`, for instance `y(z) = e^z + e^{ωz}` with `ω = e^{2πi/3}`, an entire solution that is not
rational, not doubly periodic, and not `R(e^{az})`; the list's Update 1.36 records the problem as
solved by this example. Source: W. K. Hayman and E. F. Lingham, Research Problems in Function
Theory, Fiftieth Anniversary Edition (2019), arXiv:1809.07200, Problem 1.36 (A. Eremenko);
resolution: A. Eremenko, L. Liao and T. W. Ng, Meromorphic solutions of higher order Briot–Bouquet
differential equations, Math. Proc. Cambridge Philos. Soc. 146 (2009), no. 1, 197-206,
arXiv:0707.2898; recorded in Hayman–Lingham, Update 1.36, §1: W is the class of doubly periodic
functions, rational functions and R(e^{az}) with R rational; Theorem 1: every meromorphic solution
with at least one pole belongs to W; 'It is not true that all meromorphic solutions of higher order
Briot–Bouquet equations belong to W, a simple counterexample is y‴ = y'; Update 1.36: they 'give an
example of an entire solution which is neither rational, nor a rational function of an exponential',
https://arxiv.org/abs/0707.2898.
-/
public theorem entireSolutionsInClassW_refuted : ¬ entireSolutionsInClassW := by
  intro h
  let F : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.X 1
  have hF : F ≠ 0 := by
    intro hzero
    have heval := congrArg (MvPolynomial.eval ![(1 : ℂ), 0]) hzero
    norm_num [F] at heval
  have hd : Differentiable ℂ witness := fun z => (witness_analytic z (mem_univ _)).differentiableAt
  have hderiv (z : ℂ) : iteratedDeriv 3 witness z = witness z := by
    have hω : ContDiffAt ℂ 3 (fun x : ℂ => exp (omega * x)) z := by fun_prop
    change iteratedDeriv 3 (fun x => exp x + exp (omega * x)) z = witness z
    rw [iteratedDeriv_fun_add contDiff_exp.contDiffAt hω, iteratedDeriv_cexp_const_mul, omega_cube]
    simp only [iteratedDeriv_eq_iterate, iter_deriv_exp, one_mul, witness]
  have hW := h 3 (by decide) F hF witness hd (fun z => by simp [F, hderiv])
  rcases hW with ⟨ω₁, ω₂, hli, hperiod⟩ | ⟨P, Q, hQ, hrat⟩ | ⟨a, ha, P, Q, hQ, hrat⟩
  · exact hli.ne_zero 0 (witness_period_eq_zero (fun z => (hperiod z).1))
  · exact witness_not_rational P Q hQ hrat
  · exact witness_not_rational_in_exp a ha P Q hQ hrat

end MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted
