/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Interval mass of the upper half-plane Poisson kernel -/

open Filter Real
open scoped Topology

namespace MathlibExt.Analysis.Complex

/-- **Interval mass of the Poisson kernel at small height.** Fix real numbers $s<t$ and
$w\in\mathbb R$. The claim attributed to Teschl is that for every height $y>0$ the normalized
mass on $[s,t]$ of the Poisson kernel centered at $w$ is given by the oriented Lebesgue integral

$$
K_y(w) = \frac{1}{\pi}\int_s^t \frac{y}{(x-w)^2+y^2}\,dx
= \frac{1}{\pi}\left(\arctan\frac{t-w}{y}-\arctan\frac{s-w}{y}\right),
$$

and that as $y$ tends to zero from above, $K_y(w)$ tends to $1$ if $w\in(s,t)$, to $1/2$ at
either endpoint, and to $0$ if $w\notin[s,t]$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §3.4,
proof of Theorem 3.23, p. 124, immediately after
(3.104)–(3.105))][teschl2014mathematical] (not read; unverified). -/
theorem_wanted poissonKernel_intervalMass_eq_and_tendsto {s t : ℝ} (hst : s < t) (w : ℝ) :
    let K : ℝ → ℝ := fun y ↦ π⁻¹ * ∫ x in s..t, y / ((x - w) ^ 2 + y ^ 2)
    (∀ y : ℝ, 0 < y → K y = π⁻¹ * (arctan ((t - w) / y) - arctan ((s - w) / y))) ∧
      Tendsto K (𝓝[>] 0) (𝓝 (if s < w ∧ w < t then 1 else if w = s ∨ w = t then 1 / 2 else 0))

end MathlibExt.Analysis.Complex
