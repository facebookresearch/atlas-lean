/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal

/-!
# Two contour integrals from 0 to 1 + i

The function $F(x + iy) = x^2 + y + ixy$ is integrated from $0$ to $1 + i$ along the arc of the
parabola $y = x^2$ and along the straight segment. The values are $4/15 + 5i/4$ and
$1/2 + 7i/6$: for this integrand the contour integral depends on the path, not only on its
endpoints.

## Main results

- `Complex.curveIntegral_parabolicArc`: the integral along the parabolic arc.
- `Complex.curveIntegral_diagonalSegment`: the integral along the segment.

## Implementation notes

A contour integral `∫_γ F(z) dz` is Mathlib's `curveIntegral` of the 1-form
`F z • ContinuousLinearMap.id ℂ ℂ`, as in `MathlibExt/Analysis/Complex/ContourIntegral.lean`:
the integral over `0 ≤ t ≤ 1` of `F (γ t)` times the derivative of `γ` within `[0, 1]`. A path
is determined by its values on `[0, 1]`, so each theorem takes any path with the given
parametrization there. Cain defines the integral through Riemann sums along the curve (§4.1,
p. 4.2) and evaluates it by the parameter integral (§4.2, p. 4.3).

## References

- [G. Cain, *Complex Analysis* (Chapter 4, §4.2)][cain2001complex]
-/

public section

open MeasureTheory Set

namespace Complex

-- The contour integral along a path that agrees on `[0, 1]` with `g`, where `g` has derivative
-- `g' t` at each `0 < t < 1`, is the parameter integral of `f (g t) * g' t`.
private theorem curveIntegral_eq_integral_of_eq_of_hasDerivAt {a b : ℂ} {γ : Path a b}
    {g g' : ℝ → ℂ} (hγ : ∀ t : unitInterval, γ t = g t)
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) (f : ℂ → ℂ) :
    (∫ᶜ z in γ, f z • ContinuousLinearMap.id ℂ ℂ) = ∫ t in (0 : ℝ)..1, f (g t) * g' t := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [hne] with t ht1 ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hext : ∀ s ∈ Icc (0 : ℝ) 1, γ.extend s = g s := fun s hs => by
    rw [Path.extend_apply γ hs]
    exact hγ ⟨s, hs⟩
  have hev : γ.extend =ᶠ[nhds t] g := Filter.eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) hext
  rw [((hg t ht').congr_of_eventuallyEq hev).deriv, hext t (Ioo_subset_Icc_self ht')]
  simp

/-- **Contour integral of x² + y + ixy along the arc of y = x² from 0 to 1 + i.**
Let $F(x + iy) = x^2 + y + ixy$ for real $x$ and $y$, and let $\gamma$ be a path in $\mathbb{C}$
from $0$ to $1 + i$ with $\gamma(t) = t + it^2$ for $0 \le t \le 1$, the arc of the parabola
$y = x^2$ between these points. Then

$$\int_\gamma F(z)\,dz = \int_0^1 F(t + it^2)\,(1 + 2it)\,dt = \frac{4}{15} + \frac{5}{4}\,i.$$

Here $\int_\gamma F(z)\,dz$ is the integral over $0 \le t \le 1$ of $F(\gamma(t))\,\gamma'(t)$,
where $\gamma'(t)$ is the derivative of $\gamma$ within $[0, 1]$.

Source: [G. Cain, *Complex Analysis* (§4.2, the integral as a parameter integral on p. 4.3 and
the example on pp. 4.3–4.4)][cain2001complex]. -/
theorem curveIntegral_parabolicArc (γ : Path (0 : ℂ) (1 + I))
    (hγ : ∀ t : unitInterval, γ t = (t : ℂ) + (t : ℂ) ^ 2 * I) :
    let F : ℂ → ℂ := fun z => z.re ^ 2 + z.im + z.re * z.im * I
    (∫ᶜ z in γ, F z • ContinuousLinearMap.id ℂ ℂ) =
        ∫ t in (0 : ℝ)..1, F (t + t ^ 2 * I) * (1 + 2 * t * I) ∧
      ∫ t in (0 : ℝ)..1, F (t + t ^ 2 * I) * (1 + 2 * t * I) = 4 / 15 + 5 / 4 * I := by
  intro F
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) + (t : ℂ) ^ 2 * I) (1 + 2 * t * I) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    convert h1.add ((h1.pow 2).mul_const I) using 1
    push_cast
    ring
  refine ⟨curveIntegral_eq_integral_of_eq_of_hasDerivAt hγ hg F, ?_⟩
  -- On the arc, `F (t + t² i) * (1 + 2 t i) = 2 t² - 2 t⁴ + 5 t³ i`.
  have hF : ∀ t : ℝ, F (t + t ^ 2 * I) * (1 + 2 * t * I) =
      ((2 * t ^ 2 - 2 * t ^ 4 : ℝ) : ℂ) + ((5 * t ^ 3 : ℝ) : ℂ) * I := by
    intro t
    have hre : ((t : ℂ) + (t : ℂ) ^ 2 * I).re = t := by simp [← ofReal_pow]
    have him : ((t : ℂ) + (t : ℂ) ^ 2 * I).im = t ^ 2 := by simp [← ofReal_pow]
    simp only [F, hre, him]
    apply Complex.ext <;> simp [← ofReal_pow] <;> ring
  simp_rw [hF]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  push_cast
  ring

/-- **Contour integral of x² + y + ixy along the segment from 0 to 1 + i.**
Let $F(x + iy) = x^2 + y + ixy$ for real $x$ and $y$, and let $\gamma$ be a path in $\mathbb{C}$
from $0$ to $1 + i$ with $\gamma(t) = (1 + i)t$ for $0 \le t \le 1$, the straight segment between
these points. Then

$$\int_\gamma F(z)\,dz = \int_0^1 F((1 + i)t)\,(1 + i)\,dt = \frac{1}{2} + \frac{7}{6}\,i.$$

Here $\int_\gamma F(z)\,dz$ is the integral over $0 \le t \le 1$ of $F(\gamma(t))\,\gamma'(t)$,
where $\gamma'(t)$ is the derivative of $\gamma$ within $[0, 1]$.

Source: [G. Cain, *Complex Analysis* (§4.2, the integral as a parameter integral on p. 4.3 and
the example on pp. 4.3–4.5)][cain2001complex]. -/
theorem curveIntegral_diagonalSegment (γ : Path (0 : ℂ) (1 + I))
    (hγ : ∀ t : unitInterval, γ t = (1 + I) * t) :
    let F : ℂ → ℂ := fun z => z.re ^ 2 + z.im + z.re * z.im * I
    (∫ᶜ z in γ, F z • ContinuousLinearMap.id ℂ ℂ) =
        ∫ t in (0 : ℝ)..1, F ((1 + I) * t) * (1 + I) ∧
      ∫ t in (0 : ℝ)..1, F ((1 + I) * t) * (1 + I) = 1 / 2 + 7 / 6 * I := by
  intro F
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (1 + I) * (t : ℂ)) (1 + I) t := by
    intro t _
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (1 + I)
  refine ⟨curveIntegral_eq_integral_of_eq_of_hasDerivAt hγ hg F, ?_⟩
  -- On the segment, `F ((1 + i) t) * (1 + i) = t + (t + 2 t²) i`: both coordinates are quadratic
  -- polynomials in `t`.
  have hF : ∀ t : ℝ, F ((1 + I) * t) * (1 + I) =
      ((0 + 1 * t + 0 * t ^ 2 : ℝ) : ℂ) + ((0 + 1 * t + 2 * t ^ 2 : ℝ) : ℂ) * I := by
    intro t
    have hre : ((1 + I) * (t : ℂ)).re = t := by simp
    have him : ((1 + I) * (t : ℂ)).im = t := by simp
    simp only [F, hre, him]
    apply Complex.ext <;> simp [← ofReal_pow] <;> ring
  simp_rw [hF]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_quadratic,
    integral_quadratic]
  push_cast
  ring

end Complex
