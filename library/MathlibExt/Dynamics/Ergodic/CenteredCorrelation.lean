/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Centered correlations

The lag acts on the first observable by pullback along the iterate of the transformation.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Dynamics.Ergodic.Mixing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- **Centered correlation.** Suppose $T : X \to X$ is measurable and preserves the probability
measure $\mu$ on $X$. For real $L^2(\mu)$ classes $f,g$ and an integer $n \ge 0$, set

$$
c_n^T(f,g) = \int_X f(T^n x)g(x)\,d\mu(x) - \left(\int_X f\,d\mu\right)
  \left(\int_X g\,d\mu\right).
$$

Here $T^n$ is the $n$-fold iterate, with $T^0$ the identity. The correlation is signed.
The formula can be written for any measure, but we require a probability measure so that the two
integrals in the subtracted term are means.

Source: [F. Paulin, *Introduction aux systèmes dynamiques topologiques et différentiables*
(2022–23 preliminary version, §3.3, p. 56) (not read; unverified)][paulin2022systemes]. -/
noncomputable def centeredCorrelation [_hμ : IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (n : ℕ) (f g : Lp ℝ 2 μ) : ℝ :=
  (∫ x, Lp.compMeasurePreserving T^[n] (hT.iterate n) f x * g x ∂μ) -
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ)

end MathlibExt.Dynamics.Ergodic.Mixing
