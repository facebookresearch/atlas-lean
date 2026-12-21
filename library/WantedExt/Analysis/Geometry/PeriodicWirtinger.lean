/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Batteries.Util.ProofWanted

/-! # Wirtinger's inequality for periodic functions -/

@[expose] public section

namespace MetaMathlibExt

/-- **Wirtinger's inequality for periodic functions.** Let $f:\mathbb R\to\mathbb R$ be
continuous and $2\pi$-periodic. Suppose there is a finite strictly increasing partition of
$[0,2\pi]$ on whose closed subintervals $f$ is $C^1$ in the within-interval sense; derivatives
need not match at a partition point. Write $m=(2\pi)^{-1}\int_0^{2\pi}f(\theta)\,d\theta$.
Then the integral of $(f-m)^2$ over the period is no greater than the integral of $(f')^2$.
The usual derivative (totalized in Lean) agrees with the derivative on each open piece;
its values at the finitely many partition points do not affect the integral.
Equality holds if and only if there are real $a,b$ such that
$f(\theta)=m+a\cos\theta+b\sin\theta$ for every real $\theta$.

Source: [A. Treibergs, *Inequalities that Imply the Isoperimetric Inequality*
(4 March 2002, §6, Wirtinger's inequality and (7)–(9), pp. 11–12)][treibergs2002isoperimetric];
[T. Toro, *The isoperimetric problem* (Part III, Wirtinger inequality, slides 6–7,
5 May 2021)][toro2021isoperimetric]. -/
theorem_wanted wirtinger_inequality_periodic (f : ℝ → ℝ)
    (hperiodic : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f)
    (hpiecewise : ∃ n : ℕ, ∃ cut : Fin (n + 2) → ℝ,
      StrictMono cut ∧ cut 0 = 0 ∧ cut (Fin.last (n + 1)) = 2 * Real.pi ∧
        ∀ i : Fin (n + 1), ContDiffOn ℝ 1 f (Set.Icc (cut i.castSucc) (cut i.succ))) :
    let mean := (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)
    let centeredEnergy := ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - mean) ^ 2
    let derivativeEnergy := ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv f θ) ^ 2
    centeredEnergy ≤ derivativeEnergy ∧
      (centeredEnergy = derivativeEnergy ↔
        ∃ a b : ℝ, ∀ θ : ℝ, f θ = mean + a * Real.cos θ + b * Real.sin θ)

end MetaMathlibExt
