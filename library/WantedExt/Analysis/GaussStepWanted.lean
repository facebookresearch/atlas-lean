/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.CondensedMatter.Transport.FickDiffusion

/-!
# Gaussian primitive for a step on the line

The spatial primitive, starting at the left end of the real line, of the unit-mass diffusion
Gaussian for diffusivity $k > 0$ and time $t > 0$: it satisfies the rescaled identity, solves
the diffusion equation and takes step initial data away from the discontinuity.
-/

open MeasureTheory Set Filter Topology Real

open scoped intervalIntegral Interval

@[expose] public section

namespace WantedExt.Analysis.GaussStepWanted

/-- **Gaussian step primitive.** For diffusivity $k > 0$ and time $t > 0$, the function
$U(x, t) = \int_{-\infty}^x G(y, t)\,dy$ is the spatial primitive, starting at the left end
of the real line, of the unit-mass diffusion Gaussian
$G(y, t) = (4\pi k t)^{-1/2}\exp(-y^2/(4kt))$. Outside this range the Lean definition is
unrestricted: for $k > 0$ and $t \le 0$ the Gaussian is identically zero, so $U(x, t) = 0$.
Source: Victor Ivrii,
[*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=112),
University of Toronto APM346, §3.1, (3.1.9)–(3.1.11). -/
private noncomputable def stepPrimitive (k x t : ℝ) : ℝ :=
  ∫ y in Set.Iic x, CondensedMatter.Diffusion.gauss 1 k y t

/-- **Step solution of the diffusion equation.** For diffusivity $k > 0$, time $t > 0$ and every
real $x$, the Gaussian step primitive satisfies the rescaled identity
$U(x, t) = \frac{1}{\sqrt{\pi}}\int_{-\infty}^{x/\sqrt{4kt}} e^{-s^2}\,ds$ and solves the
diffusion equation $U_t = kU_{xx}$, and it takes the pointwise step initial data
$U(x, t) \to 0$ for $x < 0$ and $U(x, t) \to 1$ for $x > 0$ as $t \downarrow 0$.
Source: Victor Ivrii,
[*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=112),
University of Toronto APM346, §3.1, Proposition 3.1.2 with (3.1.11)–(3.1.12). -/
theorem_wanted stepPrimitive_pde_initial (k x t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    stepPrimitive k x t
      = (1 / Real.sqrt Real.pi) * ∫ s in Set.Iic (x / Real.sqrt (4 * k * t)),
        Real.exp (-s ^ 2)
    ∧ deriv (fun t => stepPrimitive k x t) t
      = k * deriv (fun x => deriv (fun x' => stepPrimitive k x' t) x) x
    ∧ (x < 0 → Tendsto (fun t => stepPrimitive k x t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    ∧ (0 < x → Tendsto (fun t => stepPrimitive k x t) (𝓝[>] (0 : ℝ)) (𝓝 1))

end WantedExt.Analysis.GaussStepWanted

end
