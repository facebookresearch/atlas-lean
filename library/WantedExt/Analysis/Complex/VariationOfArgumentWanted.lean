/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.ArgumentPrincipleCurve

/-! # Variation of the argument on a Jordan contour -/

open Complex Set
open scoped Real

namespace MeromorphicOn

/-- **Variation of the argument on a Jordan contour.** Let $\Gamma$ be a positively oriented,
piecewise $C^1$ Jordan curve in $\mathbb C$, and let $D$ be its bounded complementary component.
Suppose $f$ is meromorphic on an open neighbourhood of $D\cup\Gamma$ and is holomorphic and
nonzero on $\Gamma$. Write $Z$ and $P$ for the numbers of zeros and poles in $D$, counted with
multiplicity. The winding number of $f\circ\Gamma$ about $0$ is $Z-P$. It equals both
$\frac{1}{2\pi i}\oint_\Gamma f'(z)/f(z)\,dz$ and $\frac{\theta(1)-\theta(0)}{2\pi}$ for a
continuous argument $\theta$ along $f\circ\Gamma$ on $[0,1]$. Traversing the contour in reverse
gives $P-Z$ instead.

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
Engineers*, 2nd ed., Princeton University Press, 2021,
[electronic edition v3.0i](https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf),
§10.2, Theorem 10.3, p. 10-12. -/
theorem_wanted windingNumber_image_eq_zeros_sub_poles {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : MeromorphicOn f Ω) {x : ℂ} {γ : Path x x} (hγ : γ.IsPiecewiseC1)
    (hsimple : InjOn γ (Iio 1)) (hpos : ∀ z ∈ (range γ).inside, windingNumber γ z = 1)
    (hmem : (range γ).inside ∪ range γ ⊆ Ω)
    (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0) :
    let η := γ.map' (f := f) (fun z hz => (hreg z hz).1.continuousAt.continuousWithinAt)
    let D := (range γ).inside
    let Z := ∑ᶠ z ∈ D, (divisor f Ω)⁺ z
    let P := ∑ᶠ z ∈ D, (divisor f Ω)⁻ z
    let integral := fun (δ : Path x x) =>
      (2 * π * I)⁻¹ * ∫ᶜ z in δ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ
    windingNumber η 0 = ((Z - P : ℤ) : ℂ) ∧ integral γ = windingNumber η 0 ∧
      (∃ θ : C(unitInterval, ℝ), (∀ t, η t = ‖η t‖ • exp ((θ t : ℂ) * I)) ∧
        (((θ 1 - θ 0) / (2 * π) : ℝ) : ℂ) = windingNumber η 0) ∧
      integral γ.symm = -integral γ ∧ windingNumber η.symm 0 = -windingNumber η 0

end MeromorphicOn
