/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-! # The unpolarized Klein–Nishina cross section -/

open Filter Real Set Topology

namespace WantedExt.Physics

/-- Construct the tree-level cross section per electron per unit outgoing photon solid angle
for unpolarized scattering off a free electron of mass $m > 0$ at rest. In rationalized units
with $\hbar = c = 1$, put $\alpha = e^2/(4\pi)$ and $r_e = \alpha/m$. At incident energy
$\omega > 0$ and scattering angle $\theta \in [0,\pi]$, the energy ratio is
$R = 1/(1+(\omega/m)(1-\cos\theta))$. The required value is
$r_e^2 R^2 (R+1/R-\sin^2\theta)/2$.

At $\omega=m$ and $\theta=\pi/2$ this gives $3r_e^2/16$. For each fixed angle the limit
as $\omega$ decreases to zero must be $r_e^2(1+\cos^2\theta)/2$.

Source: OpenMC 0.15.2, *Physics Methods* (§6.1.2, Eqs. (11)–(12) and the Thomson limit
following (12)). The density in $\cos\theta$ is divided by $2\pi$ for solid angle.
D. Millar, *A Calculation of the Differential Cross Section for Compton Scattering in
Tree-Level Quantum Electrodynamics* (University of Southampton, 2014, Eqs. (2.14) and
(3.21)) gives the spin average and normalization. The right-angle value is a substitution. -/
public def_wanted kleinNishinaDifferentialCrossSection (m e : ℝ) (hm : 0 < m) :
    let α := e ^ 2 / (4 * π)
    let r := α / m
    { σ : Ioi (0 : ℝ) → Icc (0 : ℝ) π → ℝ //
      (∀ ω θ,
        let R := 1 / (1 + (ω.val / m) * (1 - cos θ.val))
        σ ω θ = r ^ 2 / 2 * R ^ 2 * (R + 1 / R - sin θ.val ^ 2)) ∧
      σ ⟨m, hm⟩ ⟨π / 2, pi_div_two_pos.le, half_le_self pi_pos.le⟩ = 3 * r ^ 2 / 16 ∧
      ∀ θ, Tendsto (fun ω => σ ω θ)
        (comap (fun ω : Ioi (0 : ℝ) => ω.val) (𝓝[>] (0 : ℝ)))
        (𝓝 (r ^ 2 * (1 + cos θ.val ^ 2) / 2)) }

end WantedExt.Physics
