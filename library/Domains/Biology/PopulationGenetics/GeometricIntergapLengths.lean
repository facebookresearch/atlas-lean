/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ConditionalProbability

/-! # Intergap lengths and the neutral indel histogram -/

@[expose] public section

namespace WantedExt.Biology.GeometricIntergapLengthsWanted

open MeasureTheory ProbabilityTheory

/-- Number of homologous sites before the first indel at or after `start`, where
`X n ω = true` means an indel at site `n`. The value on paths with no subsequent
indel is zero; `geometric_intergap_lengths` states that these paths have probability zero. -/
noncomputable def intergapLength {Ω : Type*} (X : ℕ → Ω → Bool) (start : ℕ)
    (ω : Ω) : ℕ :=
  (hittingAfter (fun n => X (start + n)) {true} 0 ω).untopD 0

/-- The neutral-model intergap-length histogram `neutralHistogram C ρ ℓ = C * (1 - ρ) ^ ℓ` at
length `ℓ`, with scale `C` and per-site indel probability `ρ ∈ [0, 1]`; this prediction is
distinct from an observed histogram. -/
def neutralHistogram (C : ℝ) (ρ : unitInterval) (ℓ : ℕ) : ℝ :=
  C * (1 - (ρ : ℝ)) ^ ℓ

/-- The number of nucleotides in ungapped segments of a histogram `H`: `Σ_{ℓ ≥ 1} ℓ * H ℓ`
(a `tsum`, so `0` when the series is not summable). -/
noncomputable def ungappedMass (H : ℕ → ℝ) : ℝ :=
  ∑' ℓ : ℕ, if 1 ≤ ℓ then (ℓ : ℝ) * H ℓ else 0

/-- The summand of the numerator of `intergapExcess`: `ℓ * (H ℓ - C * (1 - ρ) ^ ℓ)` for
`ℓ ≥ ℓmin`, and `0` below the cutoff. -/
def weightedExcess (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval) (ℓmin ℓ : ℕ) : ℝ :=
  if ℓmin ≤ ℓ then (ℓ : ℝ) * (H ℓ - neutralHistogram C ρ ℓ) else 0

/-- Net length-weighted excess of a histogram `H` over the neutral prediction
`C * (1 - ρ) ^ ℓ` at lengths `ℓ ≥ ℓmin`, divided by `ungappedMass H`: the statistic σ of
Lunter, Ponting and Hein (2006), which uses `ℓmin = 20` for human–mouse alignments. The value
is totalized: `0` when a series is not summable or `ungappedMass H = 0`. -/
noncomputable def intergapExcess (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval)
    (ℓmin : ℕ) : ℝ :=
  (∑' ℓ : ℕ, weightedExcess H C ρ ℓmin ℓ) / ungappedMass H

end WantedExt.Biology.GeometricIntergapLengthsWanted
