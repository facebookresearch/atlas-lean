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
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mass-scaled profile for linear Airy evolution

The similarity reduction of the linear Airy equation under the mass-scaled ansatz, and the
first integral of the resulting profile equation.
-/

@[expose] public section

namespace WantedExt.Analysis.AiryMassScaledProfileWanted

open MetaMathlibExt (partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted (spacetimePoint)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Mass-scaled profile for linear Airy evolution.** Let $\phi : \mathbb{R} \to \mathbb{R}$ be
three times differentiable and suppose $u(x, t) = t^{-1/3}\phi(\xi)$ with $\xi = x t^{-1/3}$
solves $u_t = u_{xxx}$ on the line for $t > 0$; the spatial dilation and the amplitude carry
the same weight. Then the profile satisfies $\phi''' = -\frac{1}{3}(\xi\phi)'$ on $\mathbb{R}$,
and there is a constant $C$ with $\phi'' + \xi\phi/3 = C$ on $\mathbb{R}$.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021, §3.B, Example 3.B.2, (3.B.6) and the two profile equations immediately following it,
p. 117, with the dilation convention introduced in Example 3.B.1 on p. 116
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127). -/
theorem_wanted airy_mass_scaled_profile (φ : ℝ → ℝ)
    (hφ : Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
      Differentiable ℝ (deriv (deriv φ)))
    (U : (Fin 2 → ℝ) → ℝ)
    (hansatz : ∀ (x : E 1) (t : ℝ), 0 < t →
      U (spacetimePoint x t) = t ^ (-1/3 : ℝ) * φ (x 0 * t ^ (-1/3 : ℝ)))
    (hpde : ∀ (x : E 1) (t : ℝ), 0 < t →
      partialDeriv U 0 (spacetimePoint x t) =
        partialDeriv (partialDeriv (partialDeriv U 1) 1) 1 (spacetimePoint x t)) :
    (∀ ξ : ℝ, deriv (deriv (deriv φ)) ξ =
      -(1/3 : ℝ) * deriv (fun x => x * φ x) ξ) ∧
    ∃ C : ℝ, ∀ ξ : ℝ, deriv (deriv φ) ξ + ξ * φ ξ / 3 = C

end WantedExt.Analysis.AiryMassScaledProfileWanted
