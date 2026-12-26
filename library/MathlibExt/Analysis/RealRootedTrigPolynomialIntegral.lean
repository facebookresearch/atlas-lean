/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RealRootedTrigPolynomialIntegral.Reduction
public import MathlibExt.Analysis.RealRootedTrigPolynomialIntegral.Parametrization
public import MathlibExt.Analysis.RealRootedTrigPolynomialIntegral.Derivative
public import MathlibExt.Analysis.RealRootedTrigPolynomialIntegral.Moments

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The integral of a real-rooted trigonometric polynomial

We use the exponent-one case of the algebraic polynomial estimate of Saff and Sheil-Small.

With `A = z P′` and `B = n P − A`, the reduced quotient `w = A / B` fixes zero
and has unit modulus on the circle. The derivative bound yields
`‖P‖ ≤ ‖1 + w‖ / 2` there, including at common zeros of `A` and `B`. The circle
moment argument gives the integral of the right-hand side explicitly.

## References

[E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (Theorem 1, (4), (6) and (7))][saffSheilSmall1974].
-/

@[expose] public section

noncomputable section

open Set Polynomial intervalIntegral
open scoped Real

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

/-- A positive-degree polynomial with all roots on the unit circle and modulus
bounded there by one has integral of its modulus over a full period at most four.
This specializes the integral mean bound to exponent one and maximum at most one.

Source: [E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (Theorem 1, (4))][saffSheilSmall1974]. -/
theorem polynomial_bound (P : ℂ[X]) (hn : 0 < P.natDegree)
    (hr : ∀ a : ℂ, P.eval a = 0 → ‖a‖ = 1)
    (hm : ∀ a : ℂ, ‖a‖ = 1 → ‖P.eval a‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖) ≤ 4 := by
  let A := X * P.derivative
  let B := C (P.natDegree : ℂ) * P - A
  have hlt (z : ℂ) (hz : ‖z‖ < 1) : ‖A.eval z‖ < ‖B.eval z‖ := by
    simp only [B, A, eval_mul, eval_X, eval_sub, eval_C]
    exact radial_lt hn fun a ha => hz.trans_eq (hr a ha).symm
  have heq (z : ℂ) (hz : ‖z‖ = 1) : ‖A.eval z‖ = ‖B.eval z‖ := by
    simp only [B, A, eval_mul, eval_X, eval_sub, eval_C]
    exact radial_eq hn hr hz
  obtain ⟨w, hw, hw0, hwu, hwf⟩ := disk_quotient (A := A) (by simp [A]) hlt heq
  have hmajor (z : ℂ) (hz : ‖z‖ = 1) : ‖P.eval z‖ ≤ (1 / 2 : ℝ) * ‖1 + w z‖ := by
    have hb : ‖B.eval z‖ ≤ (P.natDegree : ℝ) / 2 := by
      simp only [B, A, eval_mul, eval_X, eval_sub, eval_C]
      exact reflected_bound hn hr hm hz
    have he : (P.natDegree : ℂ) * P.eval z = B.eval z * (1 + w z) := by
      rw [mul_add, mul_one, ← hwf z hz.le]
      simp [B]
    have hpos : 0 < (P.natDegree : ℝ) := Nat.cast_pos.mpr hn
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = ‖(P.natDegree : ℂ) * P.eval z‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖B.eval z‖ * ‖1 + w z‖ := by rw [he, norm_mul]
      _ ≤ (P.natDegree : ℝ) / 2 * ‖1 + w z‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by ring
  have h8 : (∫ θ in (0 : ℝ)..(2 * π), ‖1 + circleMap 0 1 θ‖) = 8 := by
    simpa [circleMap] using integral_norm_one_add_exp
  have hp : Continuous (fun θ => ‖P.eval (circleMap 0 1 θ)‖) :=
    (P.continuous.comp (continuous_circleMap 0 1)).norm
  have hc : Continuous (fun θ => (1 / 2 : ℝ) * ‖1 + w (circleMap 0 1 θ)‖) :=
    continuous_const.mul (continuous_const.add (continuous_trace hw)).norm
  calc
    _ ≤ ∫ θ in (0 : ℝ)..(2 * π), (1 / 2 : ℝ) * ‖1 + w (circleMap 0 1 θ)‖ :=
      integral_mono_on Real.two_pi_pos.le (hp.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
        (fun θ _ => hmajor _ (norm_circle θ))
    _ = 4 := by
      rw [integral_const_mul, disk_chord_integral hw hw0 hwu, h8]
      norm_num

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted

open MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

/-!
Source: T. F. Bloom, Erdős Problems, Problem #225, https://www.erdosproblems.com/225 (status
PROVED). UnsolvedMath record UM-30006777 (`EP-225`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Roots are zeros of `f` as an entire function of complex `θ`. The statement adds that `f` has a root:
a polynomial without roots is `c e^{imθ}`, for which `∫ |f| = 2π > 4`. Writing `∑ c_k z^k = z^m
Q(z)` with `Q(0) ≠ 0`, the roots of `f` correspond to the roots of `Q`, so the hypotheses say that
`Q` is nonconstant with all roots on the unit circle, the setting of Saff and Sheil-Small. Compared
with the formal-conjectures statement `ErdosProblems/225.lean` (normalized by `n ≥ 1`, `c₀ c_n ≠ 0`,
equivalent; no code imported).
-/

/--
**Erdős Problem 225 on the $L^1$ norm of real-rooted trigonometric polynomials.**
If the trigonometric polynomial $f(\theta) = \sum_{k=0}^{n} c_k e^{ik\theta}$, with complex
coefficients $c_k$, has a zero, all of its zeros are real, and
$\max_{\theta \in [0, 2\pi]} |f(\theta)| = 1$, then $\int_0^{2\pi} |f(\theta)|\,d\theta \le 4$. The
existence of a zero is an explicit hypothesis here; the source does not spell it out.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #225: "Let
$f(\theta) = \sum_{0\leq k\leq n}c_k e^{ik\theta}$ be a trigonometric polynomial all of whose roots
are real, such that $\max_{\theta\in [0,2\pi]}\lvert f(\theta)\rvert=1$. Then
$\int_0^{2\pi}\lvert f(\theta)\rvert \mathrm{d}\theta \leq 4$." "This was solved independently by
Kristiansen [Kr74] (only in the case when $c_k\in\mathbb{R}$) and Saff and Sheil-Small [SaSh74] (for
general $c_k\in \mathbb{C}$). (The original proof of Kristiansen contained an error which was later
fixed in [Kr76].)"

Source: Erdős Problem 225, as stated by T. F. Bloom, *Erdős Problems*,
<https://www.erdosproblems.com/latex/225>, statement and resolution note.
-/
def realRootedTrigPolynomialIntegralLeFour : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℂ), (∃ θ : ℂ, trigPoly n c θ = 0) →
    (∀ θ : ℂ, trigPoly n c θ = 0 → θ.im = 0) →
    (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ ≤ 1) →
    (∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖trigPoly n c θ‖ = 1) →
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trigPoly n c θ‖ ≤ 4

/--
Resolved true: Saff and Sheil-Small proved the bound for complex coefficients (Kristiansen
independently for real coefficients); equality holds for `f(θ) = (e^{iθ} - 1) / 2`.
erdosproblems.com/225 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#225, https://www.erdosproblems.com/225 (status PROVED); resolution: E. B. Saff and T. Sheil-Small,
Coefficient and integral mean estimates for algebraic and trigonometric polynomials with restricted
zeros, J. London Math. Soc. (2) 9 (1974), 16-22, erdosproblems.com/225: solved by Saff and
Sheil-Small for complex c_k (Kristiansen for real c_k), https://doi.org/10.1112/jlms/s2-9.1.16.
-/
theorem realRootedTrigPolynomialIntegralLeFour_holds :
    realRootedTrigPolynomialIntegralLeFour := by
  intro n c hzero hreal hmax hreach
  obtain ⟨P, _, _, hn, hr, he⟩ := exists_polynomial n c hzero hreal hreach
  have hm (z : ℂ) (hz : ‖z‖ = 1) : ‖P.eval z‖ ≤ 1 := by
    obtain ⟨θ, hθ, rfl⟩ := exists_angle z hz
    rw [← he θ]
    exact hmax θ hθ
  have heq (θ : ℝ) : ‖trigPoly n c θ‖ = ‖P.eval (circleMap 0 1 θ)‖ := by
    rw [he θ]
    simp [circleMap, mul_comm Complex.I]
  simp_rw [heq]
  exact polynomial_bound P hn hr hm

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted
