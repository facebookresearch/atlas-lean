/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Level-pool routing -/

namespace EarthScience

/-- **Storage indication and working range of a level pool.** On the real stage interval
`[h₀, h₁]` with `h₀ < h₁`, storage `S` and outflow `O` are continuous and vanish at `h₀`.
Storage is strictly increasing and excludes water below `h₀`. Outflow is nondecreasing,
so it may be constant on part or all of the interval. Any real parameter satisfying these
conditions can index both curves, including outflow itself when `h₀ = 0` and `O = id`.

For a routing time step `Δt > 0`, the pair consists of the function
`N h = S h / Δt + O h / 2` on `[h₀, h₁]` and the closed working interval `[0, N h₁]`.
Both curves are evaluated at the same stage. In consistent units, `S` is a volume and
`O` and `N` are volumes per unit time. The curve and time-step hypotheses restrict the
inputs to the model; the arithmetic itself does not use their proofs.

Source: [USDA Natural Resources Conservation Service, *National Engineering Handbook*,
Part 630, Chapter 17 (§630.1702(a)–(b), pp. 17–5 to 17–6; §630.1702(e)–(f),
pp. 17–9 to 17–10, equation 17–3 and Table 17–2; Example 17–1, Table 17–5, p. 17–15;
Example 17–2, step 3, p. 17–22)][nrcs2014floodRouting] (not read; unverified).

Source: [Federal Highway Administration, *Urban Drainage Design Manual*
(§8.5, Step 3, p. 8-40)][fhwa2013urbanDrainage] (not read; unverified). -/
@[expose] public noncomputable def storageIndication (h₀ h₁ : ℝ) (hh : h₀ < h₁) (S O : ℝ → ℝ)
    (_hScont : ContinuousOn S (Set.Icc h₀ h₁))
    (_hSmono : StrictMonoOn S (Set.Icc h₀ h₁)) (_hSzero : S h₀ = 0)
    (_hOcont : ContinuousOn O (Set.Icc h₀ h₁))
    (_hOmono : MonotoneOn O (Set.Icc h₀ h₁)) (_hOzero : O h₀ = 0)
    (Δt : ℝ) (_hΔt : 0 < Δt) : (Set.Icc h₀ h₁ → ℝ) × Set ℝ :=
  let N (h : Set.Icc h₀ h₁) := S h / Δt + O h / 2
  (N, Set.Icc 0 (N ⟨h₁, hh.le, le_rfl⟩))

end EarthScience
