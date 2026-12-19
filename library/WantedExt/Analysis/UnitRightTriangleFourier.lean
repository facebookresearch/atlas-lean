/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Fourier.PontryaginDualIntegral

/-!
# Fourier integral of the unit right triangle

Vertical slices give a formula valid at every frequency, including the origin.
Evaluating the inner integral introduces only the second frequency as a divisor.
-/

public section

open MeasureTheory

namespace WantedExt.Analysis

/-- **Fourier integral of the unit right triangle.** Let $u$ be the indicator of
$D=\{(x,y)\in\mathbb R^2: 0\le x\le 1,\ 0\le y\le 1-x\}$. For real $k,\ell$, use
Lebesgue area, the phase $e^{-i(kx+\ell y)}$ and the normalization $(2\pi)^{-2}$.
Then

$$
\widehat u(k,\ell)=\frac{1}{4\pi^2}
  \int_0^1 e^{-ikx}\left(\int_0^{1-x}e^{-i\ell y}\,dy\right)dx.
$$

For $\ell\ne 0$, evaluating the inner integral gives

$$
\widehat u(k,\ell)=\frac{i}{4\pi^2\ell}
  \left(e^{-i\ell}\int_0^1 e^{-i(k-\ell)x}\,dx-\int_0^1 e^{-ikx}\,dx\right).
$$

The first formula holds on both axes and on $k=\ell$.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.A, Definition 5.2.A.1,
p. 189, and Example 5.2.A.5, p. 191)][ivrii2021pde]. -/
theorem_wanted fourierIntegral_unitRightTriangle (k l : ℝ) :
    let D : Set (ℝ × ℝ) := {z | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 (1 - z.1)}
    let u : Multiplicative (ℝ × ℝ) → ℂ := fun z ↦ D.indicator (fun _ ↦ 1) z.toAdd
    let χ : PontryaginDual (Multiplicative (ℝ × ℝ)) :=
      { toFun := fun z ↦ Circle.exp (k * z.toAdd.1 + l * z.toAdd.2)
        map_one' := by simp
        map_mul' := by
          intro z w
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, mul_add]
          rw [add_add_add_comm, Circle.exp_add]
        continuous_toFun := by
          change Continuous fun z : ℝ × ℝ ↦ Circle.exp (k * z.1 + l * z.2)
          fun_prop }
    let μ := Measure.map Multiplicative.ofAdd (volume : Measure (ℝ × ℝ))
    let C : ℂ := (4 * (Real.pi : ℂ) ^ 2)⁻¹
    let F := C * PontryaginDual.fourierIntegral μ u χ
    let phase := fun a x : ℝ ↦ Complex.exp (-Complex.I * (a : ℂ) * x)
    F = C * (∫ x in (0 : ℝ)..1, phase k x * (∫ y in (0 : ℝ)..(1 - x), phase l y)) ∧
      (l ≠ 0 → F = C * Complex.I / l *
        (phase l 1 * (∫ x in (0 : ℝ)..1, phase (k - l) x) -
          (∫ x in (0 : ℝ)..1, phase k x)))

end WantedExt.Analysis
