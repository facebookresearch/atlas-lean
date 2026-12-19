/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The extinction-free distance modulus -/

namespace WantedExt.Physics

open Real

/-- For a steady isotropic source in transparent Euclidean space, with luminosity `L > 0` in one
passband and reference flux `F₀ > 0`, the flux at distance `d > 0` is `F d = L / (4 * π * d ^ 2)`
and the apparent magnitude is `m d = -(5 / 2) * logb 10 (F d / F₀)`, with `logb 10` the base-ten
logarithm. Distances are numbers of parsecs, so the reference distance `d₀ = 10 pc` is the real
number `10`, and `M = m d₀`. Then for every `d > 0`, the distance modulus is
`m d - M = 5 * logb 10 (d / d₀)`, equivalently `d / d₀ = 10 ^ ((m d - M) / 5)` (real power), which
involves neither `L` nor `F₀`. In particular a tenfold increase of the distance raises the apparent
magnitude by five: `m (10 * d) = m d + 5`.

The statement assumes no extinction, no variability between observations and one passband.

Source: Sloan Digital Sky Survey, [*The Distance Modulus*][sdss]; Andrew Fraknoi, David Morrison
and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022), §17.1.

[sdss]: https://voyages.sdss.org/expeditions/expedition-to-the-milky-way/star-clusters/distance-modulus/ -/
public theorem_wanted distance_modulus {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    let F : ℝ → ℝ := fun d => L / (4 * π * d ^ 2)
    let m : ℝ → ℝ := fun d => -(5 / 2) * logb 10 (F d / F₀)
    let d₀ : ℝ := 10
    let M : ℝ := m d₀
    ∀ d : ℝ, 0 < d →
      m d - M = 5 * logb 10 (d / d₀) ∧ d / d₀ = (10 : ℝ) ^ ((m d - M) / 5) ∧
        m (10 * d) = m d + 5

end WantedExt.Physics
