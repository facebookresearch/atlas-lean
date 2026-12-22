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

/-! # The Compton edge and the gap to full absorption -/

open Filter Real Set Topology

namespace WantedExt.Physics

/-- A photon of energy $E > 0$ scatters off a free electron of mass $m > 0$ initially at rest.
Let $c > 0$ be the speed of light and put $\varepsilon = E/(mc^2)$. At scattering angle
$\theta \in [0,\pi]$, the photon leaves with energy
$E'(\theta) = E/(1+\varepsilon(1-\cos\theta))$.

On this interval the electron's recoil energy $E - E'(\theta)$ has maximum
$2\varepsilon E/(1+2\varepsilon)$, strictly between zero and $E$. Only backscattering
attains it. The outgoing photon then carries the gap $E/(1+2\varepsilon)$ to the photopeak.
For fixed $m,c$ this gap increases strictly to $mc^2/2$ from below as $E$ tends to infinity.

Source: MIT Department of Physics, *Compton Scattering* (Junior Lab 8.13–14, 2016–17,
Appendix C, Eq. (C4), p. 10) gives the outgoing energy. The extremum, bounds and
asymptotics are requested consequences of that relation. -/
public theorem_wanted compton_edge_energy {m c E : ℝ} (hm : 0 < m) (hc : 0 < c) (hE : 0 < E) :
    let ε := E / (m * c ^ 2)
    let photon := fun θ : ℝ => E / (1 + ε * (1 - cos θ))
    let recoil := fun θ : ℝ => E - photon θ
    let edge := 2 * ε / (1 + 2 * ε) * E
    let gap := fun x : ℝ => x / (1 + 2 * (x / (m * c ^ 2)))
    IsGreatest (recoil '' Icc 0 π) edge ∧
    (∀ θ ∈ Icc 0 π, recoil θ = edge ↔ θ = π) ∧
    photon π = E / (1 + 2 * ε) ∧
    0 < edge ∧ edge < E ∧
    E - edge = gap E ∧ gap E < m * c ^ 2 / 2 ∧
    StrictMonoOn gap (Ioi 0) ∧
    Tendsto gap atTop (𝓝 (m * c ^ 2 / 2))

end WantedExt.Physics
