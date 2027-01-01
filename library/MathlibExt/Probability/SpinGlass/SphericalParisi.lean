/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import MathlibExt.Probability.SpinGlass.SphericalParisiTrials

/-!
# The spherical mixed p-spin Parisi functional

The input is a step distribution on the unit interval. We choose one of its presentations
to evaluate the objective. The assertion that *every* presentation gives the same real
greatest lower bound is separate from this definition.

## References

* [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
  spherical models* (§1, pp. 2–3)][weikuochen2012sphericalv1].
-/

@[expose] public noncomputable section

namespace MathlibExt.Probability.SpinGlass

open scoped unitInterval

/-- **Spherical mixed p-spin Parisi functional.** Let $\beta_p\ge 0$ for positive integers
$p$ with $\sum_p 2^p\beta_p^2<\infty$, and set $\xi(t)=\sum_p\beta_p^2 t^p$. Given a
step distribution $x$ on $[0,1]$ admitting a presentation as in `IsParisiPresentation`,
choose such a triple and take the real `sInf` of `sphericalParisiValues` for $\xi$ and
that triple. This uses $b>d_1$ and the derivative increment divided by $D_{i+1}$ at each
zero weight.

Source: [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
spherical models* (§1, pp. 2–3, after (1.2) and before Theorem 1)][weikuochen2012sphericalv1].
The choice of presentation and the explicit zero-weight convention are introduced here. -/
def sphericalMixedPSpinParisiFunctional
    (β : {c : ℕ+ → ℝ // (∀ p, 0 ≤ c p) ∧ Summable fun p : ℕ+ ↦ (2 : ℝ) ^ (p : ℕ) * c p ^ 2})
    (x : {f : I → ℝ // ∃ t : ℕ × (ℕ → ℝ) × (ℕ → ℝ), IsParisiPresentation f t.1 t.2.1 t.2.2}) :
    ℝ :=
  let ξ := fun t : ℝ ↦ ∑' p : ℕ+, β.val p ^ 2 * t ^ (p : ℕ)
  let (k, m, q) := x.property.choose
  sInf (sphericalParisiValues ξ k m q)

end MathlibExt.Probability.SpinGlass
