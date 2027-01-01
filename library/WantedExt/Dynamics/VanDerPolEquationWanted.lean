/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace WantedExt.Dynamics.VanDerPolEquationWanted

/-- **Van der Pol equation in the phase plane.** For a real parameter $\mu>0$ and an open
interval $I\subseteq\mathbb R$, possibly empty or unbounded, the Van der Pol oscillator on $I$
is the set of pairs of functions $x,v:\mathbb R\to\mathbb R$ that are differentiable at every
$t\in I$ and satisfy the phase equations $x'=v$ and $v'=\mu(1-x^2)v-x$ there, together with
the scalar equation $x''-\mu(1-x^2)x'+x=0$.

Source: Jiří Lebl, _Notes on Diffy Qs: Differential Equations for Engineers_, sixth edition,
version 6.11, §8.4, Example 8.4.1 and Figure 8.10, p. 373, and the discussion on pp. 373–374,
https://www.jirka.org/diffyqs/diffyqs.pdf. -/
public def_wanted vanDerPolEquation (μ : ℝ) (hμ : 0 < μ)
    (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) :
    { S : Set ((ℝ → ℝ) × (ℝ → ℝ)) //
      ∀ (x v : ℝ → ℝ), (x, v) ∈ S ↔
        ∀ t ∈ I,
          HasFDerivAt x ((ContinuousLinearMap.id ℝ ℝ).smulRight (v t)) t ∧
          HasFDerivAt v
            ((ContinuousLinearMap.id ℝ ℝ).smulRight
              (μ * (1 - x t ^ 2) * v t - x t)) t ∧
          deriv (deriv x) t - μ * (1 - x t ^ 2) * deriv x t + x t = 0 }

end WantedExt.Dynamics.VanDerPolEquationWanted
