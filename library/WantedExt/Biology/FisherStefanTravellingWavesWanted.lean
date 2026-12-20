/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.PlanarShooting.LogisticProfile
public import Domains.Biology.Dynamics.FisherKPP
public import Domains.Biology.Dynamics.FisherKPPClassification

/-! # Invading and receding Fisher–Stefan travelling waves -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.FisherStefanTravellingWavesWanted

open Filter Topology

/-- A nondimensional Fisher–Stefan wave on `z ≤ 0`, with speed `c` and Stefan
parameter `κ`. The derivative equations are those of
`MathlibExt.Biology.Dynamics.FisherKPP.IsWaveProfile` with `D = r = 1`,
restricted to `z < 0`, and `0 < U z < 1` and `V z < 0` for every `z < 0`.
The orbit approaches the saddle `(1, 0)` at `-∞` and reaches `U 0 = 0`,
where `V 0 < 0` is the left derivative of `U` and `V` is continuous from the left.
The Stefan condition is `c = -κ * V 0`.
Values of `U` and `V` on `z > 0` are unrestricted. -/
def IsFisherStefanWave (c κ : ℝ) (U V : ℝ → ℝ) : Prop :=
  (∀ z < 0, HasDerivAt U (V z) z ∧
    HasDerivAt V (-(c * V z) - U z * (1 - U z)) z) ∧
  (∀ z < 0, 0 < U z ∧ U z < 1 ∧ V z < 0) ∧
  Tendsto U atBot (𝓝 1) ∧ Tendsto V atBot (𝓝 0) ∧
  U 0 = 0 ∧ HasDerivWithinAt U (V 0) (Set.Iic 0) 0 ∧
  ContinuousWithinAt V (Set.Iic 0) 0 ∧ V 0 < 0 ∧ c = -κ * V 0

/-- The nondimensional half-line Fisher–Stefan problem has a wave of speed
`c`, for some real Stefan parameter `κ`, exactly when `c < 2`.
Thus every invading speed `0 < c < 2`, every receding speed `c < 0`,
and the stationary speed `c = 0` occur, while speeds `c ≥ 2` do not.
For each wave, its edge slope `V 0 < 0` determines `κ = -c / V 0`;
invasion, recession and stationarity correspond respectively to positive,
negative and zero `κ`. The profile has a left derivative at the edge,
and its interior derivative extends continuously to that edge.
Existence is quantified over speeds, with a corresponding `κ`.

Source: M. El-Hachem, S. W. McCue and M. J. Simpson,
"Invading and receding sharp-fronted travelling waves",
Bulletin of Mathematical Biology (2021),
doi:10.1007/s11538-021-00862-y;
arXiv:2008.00662v3,
Sections 2–2.1, Equations (1)–(7); Sections 3.1–3.2,
Equations (8)–(12), Figures 3–4; Appendix B. -/
public theorem_wanted exists_fisherStefanWave_iff (c : ℝ) :
    ((∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave c κ U V) ↔ c < 2) ∧
    (∀ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave c κ U V →
      κ = -c / V 0 ∧
      (0 < c ↔ 0 < κ) ∧ (c < 0 ↔ κ < 0) ∧ (c = 0 ↔ κ = 0))

end WantedExt.Biology.FisherStefanTravellingWavesWanted
