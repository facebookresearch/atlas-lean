/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationErgodicAverage

/-!
# Tests for the ergodic theorem for the Zeckendorf digit-sum variation

Two consequences of `zeckAdicVariation_ergodic_average`: applied to an indicator function it
gives the density of the integers `n` with `s(n + r) - s(n) = d`, and for the unique invariant
measure and a constant function it gives the limit of the plain averages.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 28 (`jis-2024-24.3.2-prop-28`).
-/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationErgodicAverage

open MeasureTheory MetaMathlibExt Filter Topology
open scoped Finset

/-- With the indicator of a value `d`, the averages are the proportions of `n < N` with
`s(n + r) - s(n) = d`, so these proportions converge to `μ(Δ^{(r)} = d)`. -/
private theorem density_of_variation (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) {r : ℕ} (hr : 1 ≤ r)
    (d : ℤ) (hf : Integrable (fun x => if zeckAdicVariation r x = d then (1 : ℂ) else 0) μ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * (#{n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d} : ℂ))
      atTop (𝓝 (∫ x, if zeckAdicVariation r x = d then (1 : ℂ) else 0 ∂μ)) := by
  have h := zeckAdicVariation_ergodic_average μ hX hT hr (fun e => if e = d then 1 else 0) hf
  simpa only [Finset.sum_boole] using h

/-- For the unique invariant measure, the shift `r = 2` and the constant function `2`, the
averages converge to `2`. -/
private theorem constant_average :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ μ zeckAdicᶜ = 0 ∧
      MeasurePreserving zeckOdometer μ μ ∧
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        (fun _ : ℤ => (2 : ℂ)) (((Nat.zeckendorf (n + 2)).length : ℤ) -
          (Nat.zeckendorf n).length)) atTop (𝓝 2) := by
  obtain ⟨μ, ⟨hprob, hX, hT⟩, -⟩ := zeckOdometer_uniquely_ergodic
  refine ⟨μ, hprob, hX, hT, ?_⟩
  have h := zeckAdicVariation_ergodic_average μ hX hT (r := 2) (by decide) (fun _ => (2 : ℂ))
    (integrable_const 2)
  simpa using h

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationErgodicAverage
