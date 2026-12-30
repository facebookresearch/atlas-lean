/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Polar angle on a slit annulus
-/

public section

namespace MathlibExt.Analysis.PDE.CylinderSobolev

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped NNReal Real

/-- **Polar angle on a slit annulus.** Remove the positive horizontal ray from the planar
annulus $1 < \|x\| < 2$ to obtain $\Omega$. Kinnunen states that there is a function
$u : \mathbb R^2 \to \mathbb R$ with the following properties on $\Omega$ (its values
elsewhere are unrestricted):

* At each $x \in \Omega$, $u(x)$ is the unique $\theta \in (0,2\pi)$ satisfying
  $x = \|x\|(\cos\theta,\sin\theta)$.
* This bounded angle belongs to $W^{1,\infty}(\Omega)$, with weak derivatives tested against
  smooth functions compactly supported in $\Omega$.
* It is Lipschitz on a neighbourhood of each point of $\Omega$, but for every
  $0 < \alpha \le 1$ and finite $C \ge 0$ the estimate $|u(x)-u(y)| \le C\|x-y\|^\alpha$
  fails for some $x,y \in \Omega$. This rules out a global Lipschitz bound ($\alpha = 1$).

Source: [Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026, §3.4, Example 3.33, p. 81;
§3.3, p. 75; §1.1, Definition 1.2 and Remarks 1.3(1), pp. 2–3)][kinnunen2026sobolev]
(not read; unverified). -/
theorem_wanted polarAngle_slitAnnulus :
    let Ω := {x : E 2 | 1 < ‖x‖ ∧ ‖x‖ < 2 ∧ ¬ (0 < x 0 ∧ x 1 = 0)}
    ∃ u : E 2 → ℝ,
      (∀ x ∈ Ω, ∀ θ : ℝ, θ = u x ↔ θ ∈ Set.Ioo 0 (2 * π) ∧
        x 0 = ‖x‖ * Real.cos θ ∧ x 1 = ‖x‖ * Real.sin θ) ∧
      MemSobolevOn 1 ⊤ Ω u ∧ LocallyLipschitzOn Ω u ∧
      ∀ α ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ C, ¬ HolderOnWith C α u Ω

end MathlibExt.Analysis.PDE.CylinderSobolev
