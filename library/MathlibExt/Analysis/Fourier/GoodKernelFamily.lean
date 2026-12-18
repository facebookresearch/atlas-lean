/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Good kernel families on the circle

For a family `K : ℝ → ℝ → ℂ` of kernels indexed by `ε > 0`, this file defines

* `IsGoodKernelFamily K`: each `K ε` is `2π`-periodic and integrable over `[-π, π]`, the
  normalized integral of `K ε` over that period is `1`, a constant bounds the normalized integrals
  of `‖K ε‖` for all `ε`, and for every `δ > 0` the integral of `‖K ε‖` over `δ < |t| ≤ π` tends
  to `0` as `ε` tends to `0` from above.

## Implementation notes

The kernels are `2π`-periodic functions on `ℝ`, integrated over the period `[-π, π]` with interval
integrals, so the circle `ℝ/2πℤ` itself does not appear. Only the kernels at `ε > 0` matter. They
take complex values and need not be nonnegative: only the normalization uses `K ε` itself, and the
other two conditions its absolute value.

## References

* [J. Kinnunen, *Partial Differential Equations*][kinnunen2025pde]
-/

@[expose] public section

open Filter MeasureTheory Real Topology

namespace MathlibExt.Analysis.Fourier

/-- **Good kernel family on the circle.** For each $\varepsilon > 0$ let the kernel
$K_\varepsilon : \mathbb{R} \to \mathbb{C}$ have period $2\pi$ and be integrable over one period
$[-\pi, \pi]$. We call $(K_\varepsilon)_{\varepsilon > 0}$ good if the following three conditions
hold.

1. At every scale $\varepsilon > 0$,
   $\frac{1}{2\pi} \int_{-\pi}^{\pi} K_\varepsilon(t)\, dt = 1$.
2. A finite constant $M$ bounds
   $\frac{1}{2\pi} \int_{-\pi}^{\pi} |K_\varepsilon(t)|\, dt$ for all $\varepsilon > 0$.
3. For each fixed $\delta > 0$,
   $\int_{\delta < |t| \le \pi} |K_\varepsilon(t)|\, dt \to 0$ as $\varepsilon \downarrow 0$.

Only the first integral uses the kernel itself rather than its absolute value, and the kernels need
not be nonnegative.

Source: [J. Kinnunen, *Partial Differential Equations* (§2.14, Definition 2.72,
p. 61)][kinnunen2025pde], where a family of $2\pi$-periodic kernels is called good under these
three conditions; here the kernels take complex values and are asked to be integrable over
$[-\pi, \pi]$. -/
def IsGoodKernelFamily (K : ℝ → ℝ → ℂ) : Prop :=
  (∀ ε > 0, Function.Periodic (K ε) (2 * π) ∧ IntervalIntegrable (K ε) volume (-π) π) ∧
  (∀ ε > 0, (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, K ε t = 1) ∧
  (∃ M : ℝ, ∀ ε > 0, (2 * π)⁻¹ * ∫ t in (-π)..π, ‖K ε t‖ ≤ M) ∧
  ∀ δ > 0, Tendsto (fun ε ↦ ∫ t in {t : ℝ | δ < |t| ∧ |t| ≤ π}, ‖K ε t‖) (𝓝[>] 0) (𝓝 0)

end MathlibExt.Analysis.Fourier
