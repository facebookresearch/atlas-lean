/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Scalar actions depending on acceleration
-/

@[expose] public section

namespace MathlibExt.Analysis.Variational

open Set
open scoped ContDiff

/-- **Scalar acceleration action with terminal cost.** Fix real times $t_0 < t_1$ and a real
curve $q$ smooth on $[t_0,t_1]$. For smooth real functions $L(z,v,a,t)$ of position, velocity,
acceleration and time, and $M(z,v)$ of position and velocity, the action is

$$
S[q] = \int_{t_0}^{t_1} L(q(t),q'(t),q''(t),t)\,dt + M(q(t_1),q'(t_1)).
$$

Both derivatives are taken within the interval, so the endpoint derivatives are one-sided.
The time order and smoothness hypotheses specify the domain of the action even though the
integral and derivative operations are defined for arbitrary inputs.

Source: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346,
7 June 2021 snapshot (Assumption 10.1.1, p. 297, for smoothness; §10.2.5, (10.2.16), p. 305,
for the integral and the text after (10.2.18), p. 306, for the terminal cost)][ivrii2021pde]. -/
noncomputable def scalarAccelerationAction (t₀ t₁ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (M : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (_ht : t₀ < t₁)
    (_hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2.1 p.2.2.2))
    (_hM : ContDiff ℝ ∞ (fun p : ℝ × ℝ => M p.1 p.2))
    (_hq : ContDiffOn ℝ ∞ q (Icc t₀ t₁)) : ℝ :=
  let v := derivWithin q (Icc t₀ t₁)
  let a := derivWithin v (Icc t₀ t₁)
  (∫ t in t₀..t₁, L (q t) (v t) (a t) t) + M (q t₁) (v t₁)

end MathlibExt.Analysis.Variational
