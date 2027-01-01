/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.HartogsExtension
public import Physlib.Mathematics.Calculus.Wirtinger.Basic

@[expose] public section

namespace MathlibExt.Dynamics.PlanarHopfNormalFormWanted

/-- For `G : ℂ → ℂ` and natural numbers `j,k`, apply the barred Wirtinger derivative `k` times,
then the unbarred derivative `j` times, and evaluate at `0`. Each operator uses the real Fréchet
derivative, taken as zero where it does not exist. No factorial is included. -/
noncomputable def complexTaylorCoefficient (G : ℂ → ℂ) (j k : ℕ) : ℂ :=
  let dz : (ℂ → ℂ) → ℂ → ℂ := fun g => Physlib.Wirtinger.dWirtingerDir g 1
  (dz^[j] (MathlibExt.Analysis.Complex.HartogsWanted.barDeriv^[k] G)) 0

/-- For `G : ℂ → ℂ` and `ω₀ : ℝ`, put `gⱼₖ = complexTaylorCoefficient G j k`. Return
`Re(i g₂₀ g₁₁ + ω₀ g₂₁)/(2 ω₀²)`, with value zero when `ω₀ = 0`. -/
noncomputable def firstLyapunovCoefficient (G : ℂ → ℂ) (ω₀ : ℝ) : ℝ :=
  (Complex.I * complexTaylorCoefficient G 2 0 * complexTaylorCoefficient G 1 1 +
    (ω₀ : ℂ) * complexTaylorCoefficient G 2 1).re / (2 * ω₀ ^ 2)

end MathlibExt.Dynamics.PlanarHopfNormalFormWanted
