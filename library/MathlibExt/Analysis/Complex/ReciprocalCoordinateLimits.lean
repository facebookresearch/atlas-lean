/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Finite limits at infinity in the reciprocal coordinate

A complex function has a finite limit at infinity exactly when its composition with `u ↦ 1 / u`
has that limit as `u` tends to zero through nonzero values. Large `|z|` is the filter
`Bornology.cobounded ℂ`, and the punctured approach to zero is `𝓝[≠] 0`.

The proof transports the limit along inversion: Mathlib's `Filter.inv_cobounded₀` identifies the
image of the cobounded filter under inversion with `𝓝[≠] 0`, and
`Filter.tendsto_comp_inv_filter_inv_iff` moves a limit across the inverse of a filter. In the
chart at infinity of the Riemann sphere, `RiemannSphere.chartInfty`, the coordinate of a nonzero
finite point `z` is `1 / z`; the statement here stays in the plane.
-/

public section

open Filter Topology Bornology

namespace Complex

/-- **A finite limit at infinity in the reciprocal coordinate.** For a complex function $f$
and a finite $b \in \mathbb{C}$, $f(z) \to b$ as $z \to \infty$ (that is, $|f(z) - b| < \varepsilon$
for all sufficiently large $|z|$, for every $\varepsilon > 0$) if and only if $f(1/u) \to b$ as
$u \to 0$ through nonzero values.

Here $f$ is defined on all of $\mathbb{C}$, which is more general than a function on
$\{z : |z| > R_0\}$ for some $R_0 > 0$: such a function extends arbitrarily to $\mathbb{C}$, and
neither side depends on the values of $f$ on $\{z : |z| \le R_0\}$.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 2, “Riemann Sphere,” subsection
“Infinite Limits,” the second equivalence of the theorem following Examples
1–3)][poncecampuzano2019complex] (not read; unverified). -/
theorem tendsto_cobounded_iff_tendsto_comp_inv_nhdsNE_zero (f : ℂ → ℂ) (b : ℂ) :
    Tendsto f (cobounded ℂ) (𝓝 b) ↔ Tendsto (fun u => f u⁻¹) (𝓝[≠] 0) (𝓝 b) := by
  rw [← inv_cobounded₀, tendsto_comp_inv_filter_inv_iff]

end Complex
