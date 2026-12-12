/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

/-! # Scalar model-reference adaptive tracking -/

namespace ControlTheory

open Filter MeasureTheory
open MathlibExt.Analysis.ODE.Caratheodory
open scoped Topology

/-- The scalar plant `x' = θ * x + u` tracks the stable model `xm' = -am * xm + r` under
`u = -θhat * x - am * x + r` and `θhat' = γ * x * (x - xm)`, for `am > 0` and `γ > 0`.
A reference bounded on $[0, \infty)$ and integrable on every compact subinterval is allowed,
including bounded piecewise-continuous references with jumps. The model uses the linear
Carathéodory solution predicate; the other equations are expressed by integration from zero on
locally absolutely continuous trajectories. For every choice of initial values the closed loop
has a solution on $[0, \infty)$, unique there. All three trajectories and the input are bounded
on $[0, \infty)$, and the tracking error tends to zero. No convergence of the parameter
estimate to `θ` is asserted.

Source: P. A. Ioannou and J. Sun, *Robust Adaptive Control*, Prentice Hall (1996), §6.2.2,
pp. 320–324, equations (6.2.16)–(6.2.30). Specialize to `b = bm = 1`, with the known feedforward
gain `l = 1` held fixed and feedback gain `k = θhat + am`. The source assumes a bounded,
piecewise-continuous reference and does not give a separate existence and uniqueness proof.
This formulation states those conclusions explicitly and allows a locally integrable reference:
`r` cancels from the tracking-error equation. For convergence, see also Farkas and Wegner,
[*Variations on Barbălat's lemma*](https://arxiv.org/abs/1411.1611), Theorem 1. -/
public theorem_wanted scalar_model_reference_adaptive_tracking
    (θ am γ x₀ xm₀ θhat₀ : ℝ) (ham : 0 < am) (hγ : 0 < γ) (r : ℝ → ℝ)
    (hr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hbounded : ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → |r t| ≤ R) :
    let u (x θhat : ℝ → ℝ) (t : ℝ) := -θhat t * x t - am * x t + r t
    let solution (x xm θhat : ℝ → ℝ) :=
      (∀ T : ℝ, 0 ≤ T →
        IsSolution ((-am) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
          0 T r xm₀ xm ∧
        AbsolutelyContinuousOnInterval x 0 T ∧ AbsolutelyContinuousOnInterval θhat 0 T) ∧
      (∀ t : ℝ, 0 ≤ t →
        x t = x₀ + ∫ s in 0..t, (θ * x s + u x θhat s)) ∧
      (∀ t : ℝ, 0 ≤ t →
        θhat t = θhat₀ + ∫ s in 0..t, (γ * x s * (x s - xm s)))
    ∃ x xm θhat : ℝ → ℝ,
      solution x xm θhat ∧
      (∀ x' xm' θhat' : ℝ → ℝ, solution x' xm' θhat' → ∀ t : ℝ, 0 ≤ t →
        x' t = x t ∧ xm' t = xm t ∧ θhat' t = θhat t) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        |x t| ≤ C ∧ |xm t| ≤ C ∧ |θhat t| ≤ C ∧ |u x θhat t| ≤ C) ∧
      Tendsto (fun t => x t - xm t) atTop (𝓝 0)

end ControlTheory
