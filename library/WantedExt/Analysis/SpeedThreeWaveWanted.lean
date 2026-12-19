/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.PDE.ScalarConservationLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace WantedExt.Analysis.SpeedThreeWaveWanted

open MetaMathlibExt (partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted (spacetimePoint)

/-- **Speed-three wave data and the moving wall trace.** Let $F,G : \mathbb{R} \to
\mathbb{R}$ be differentiable, and let $u(x,t)=F(x+3t)+G(x-3t)$ for all real $x,t$.
Suppose $u_{tt}=9u_{xx}$ on $x>-t$, $u(x,0)=4\cos x$ and $u_t(x,0)=18\sin x$
for $x>0$, and $u_x(-t,t)=0$ for every real $t$. Then there is a constant
$C\in\mathbb{R}$ such that $F(s)-C=-\cos s$ and $G(s)+C=5\cos s$ for $s>0$.
For every real $t$, $u_x(-t,t)=F'(2t)+G'(-4t)$ and hence
$F'(2t)+G'(-4t)=0$. For $t\ne0$, either $2t>0>-4t$ or $2t<0<-4t$.
Partial derivatives are taken along the coordinate axes, with a derivative that
does not exist assigned the value zero.

Source: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=82),
University of Toronto APM346, snapshot of 7 June 2021, §2.6.1, Example 2.6.6,
(2.6.21)–(2.6.27), p. 72; §2.3.2, (2.3.7), p. 46. -/
public theorem_wanted speedThree_waveData_movingWallTrace :
    let p : ℝ → ℝ → (Fin 2 → ℝ) :=
      fun x t => spacetimePoint (EuclideanSpace.single (0 : Fin 1) x) t
    ∀ (u : (Fin 2 → ℝ) → ℝ) (F G : ℝ → ℝ)
      (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
      (h_rep : ∀ x t : ℝ, u (p x t) = F (x + 3 * t) + G (x - 3 * t))
      (h_wave : ∀ x t : ℝ, -t < x →
        partialDeriv (partialDeriv u 0) 0 (p x t) =
          9 * partialDeriv (partialDeriv u 1) 1 (p x t))
      (h_initial : ∀ x : ℝ, 0 < x →
        u (p x 0) = 4 * Real.cos x ∧ partialDeriv u 0 (p x 0) = 18 * Real.sin x)
      (h_wall : ∀ t : ℝ, partialDeriv u 1 (p (-t) t) = 0),
      (∃ C : ℝ, ∀ s : ℝ, 0 < s →
        F s - C = -Real.cos s ∧ G s + C = 5 * Real.cos s) ∧
      (∀ t : ℝ, partialDeriv u 1 (p (-t) t) =
        deriv F (2 * t) + deriv G (-4 * t)) ∧
      (∀ t : ℝ, deriv F (2 * t) + deriv G (-4 * t) = 0) ∧
      ∀ t : ℝ, t ≠ 0 →
        (0 < 2 * t ∧ -4 * t < 0) ∨ (2 * t < 0 ∧ 0 < -4 * t)

end WantedExt.Analysis.SpeedThreeWaveWanted
