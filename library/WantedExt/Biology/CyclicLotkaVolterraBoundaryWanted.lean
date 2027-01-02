/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.CyclicLotkaVolterraAveraging
public import MathlibExt.Probability.Diffusion.BoundaryClassification

/-!
# Boundary classification of the averaged cyclic Lotka–Volterra SDE

The target statement of Barré, Fernandez and Panel's Lemma 2.7: for the diffusion
`dZ = 3 (a m(Z) - Z) dt + √(6 Z m(Z)) dW` on `(0, 1/27)` obtained by averaging the stochastic
cyclic Lotka–Volterra system over its periodic loops, the centre `z = 1/27` is an entrance
boundary for every switching rate `a ≥ 0`, while the boundary of the simplex `z = 0` is entrance
for `a ≥ 1`, regular for `0 < a < 1` and exit for `a = 0`. The loop data and the coefficients
come from `Domains.Biology.Ecology.CyclicLotkaVolterraAveraging`; the boundary classes are
Feller's analytic integral test of `MathlibExt.Probability.Diffusion.BoundaryClassification`,
applied to `W = 27 Z` on `(0, 1)`.
-/

@[expose] public section

namespace WantedExt.Biology.CyclicLotkaVolterraBoundaryWanted

open Set MathlibExt.Probability.Diffusion Domains.Biology.Ecology.CyclicLotkaVolterraAveraging

/-- **Boundary classification of the averaged cyclic Lotka–Volterra SDE.** Let `a ≥ 0` be the
spontaneous switching rate, and consider `dZ = 3 (a m(Z) - Z) dt + √(6 Z m(Z)) dW` on
`(0, 1/27)`, with `m = loopMean` the loop average `-⟨x₁ ẋ₀⟩_z` over the periodic orbit
`{x₀ x₁ x₂ = z}` of the cyclic Lotka–Volterra flow `ẋᵢ = xᵢ (x_{i-1} - x_{i+1})`. Its image
`W = 27 Z` on `(0, 1)` has drift `rescaledDrift a` and diffusion coefficient `rescaledDiffusion`
(generator `(rescaledDiffusion / 2) f'' + rescaledDrift a f'`). For every interior basepoint
`c ∈ (0, 1)`:

* the endpoint `1` of `W` (the centre `z = 1/27` of the simplex) is an entrance boundary;
* if `a ≥ 1`, the endpoint `0` (the boundary `z = 0` of the simplex) is an entrance boundary;
* if `0 < a < 1`, the endpoint `0` is a regular boundary;
* if `a = 0`, the endpoint `0` is an exit boundary.

The boundary classes are Feller's analytic integral test (`IsEntranceBoundaryAtOne` and the
others), each including the standing hypotheses `IsFellerAdmissible` at `c`: positivity and
continuity of the diffusion coefficient on `(0, 1)` and continuity of drift over diffusion
coefficient there. They record which Feller functionals are finite; attainability of the
boundary by the process is not claimed.

Source: J. Barré, B. Fernandez and G. Panel, "Slow-fast dynamics in stochastic Lotka–Volterra
systems", *Ann. Inst. Henri Poincaré Probab. Stat.* 61 (2025), 1878–1896,
https://doi.org/10.1214/24-aihp1467, Section 2.5, SDE (2) and Lemma 2.7. -/
public theorem_wanted boundary_classification_of_averaged_sde (a : ℝ) (ha : 0 ≤ a) (c : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    IsEntranceBoundaryAtOne (rescaledDrift a) rescaledDiffusion c ∧
      (1 ≤ a → IsEntranceBoundaryAtZero (rescaledDrift a) rescaledDiffusion c) ∧
      (0 < a → a < 1 → IsRegularBoundaryAtZero (rescaledDrift a) rescaledDiffusion c) ∧
      (a = 0 → IsExitBoundaryAtZero (rescaledDrift a) rescaledDiffusion c)

end WantedExt.Biology.CyclicLotkaVolterraBoundaryWanted
