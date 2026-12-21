/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Recovery of a point value from a weighted integral

On the unit interval, the value of a continuously differentiable function at a point, minus its
average against a weight of total integral one, is the integral of its derivative against a kernel
made of partial integrals of the weight.
-/

public section

namespace WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted

/-- **Recovery of a point value from a weighted integral.** Let $w : [0,1] \to \mathbb{R}$ be
continuous with $\int_0^1 w(s)\,ds = 1$, and let $x \in [0,1]$. Define the kernel
$K_x(t) = \int_0^t w(s)\,ds$ for $t \le x$ and $K_x(t) = -\int_t^1 w(s)\,ds$ for $t > x$. Then
every $u : [0,1] \to \mathbb{C}$ that is continuously differentiable on $[0,1]$ satisfies

$$u(x) - \int_0^1 w(t)\,u(t)\,dt = \int_0^1 K_x(t)\,u'(t)\,dt.$$

Here $w$ and $u$ are functions on $\mathbb{R}$ of which only the values on $[0,1]$ matter, and
$u'$ is the derivative of $u$ on $\mathbb{R}$: at each interior point of $[0,1]$ it is the
derivative of $u$ on $[0,1]$, and the two endpoints do not change the integral. All integrals are
oriented interval integrals for Lebesgue measure.

Source: J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, §10.4,
Lemma 10.24, pp. 265–266 (not read; unverified). -/
theorem_wanted sub_integral_mul_eq_integral_kernel_mul_deriv {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (hw_int : ∫ s in (0 : ℝ)..1, w s = 1)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let K : ℝ → ℝ := fun t ↦ if t ≤ x then ∫ s in (0 : ℝ)..t, w s else -∫ s in t..1, w s
    u x - ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t = ∫ t in (0 : ℝ)..1, (K t : ℂ) * deriv u t

end WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted
