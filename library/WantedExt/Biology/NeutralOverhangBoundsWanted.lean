/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.GeometricIntergapLengthsWanted

/-! # Neutral overhang and bounds on indel-purified DNA -/

@[expose] public section

namespace WantedExt.Biology.NeutralOverhangBoundsWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GeometricIntergapLengthsWanted

/-- **Number of sites up to and including the first indel**
`neutralDistance X ω = intergapLength X 0 ω + 1`: the number of sites from
site `0` up to and including the first indel. On paths with no indel its value is
`1`, since `intergapLength` defaults to `0`; `geometric_intergap_lengths` states that
such paths have probability zero under its hypotheses. -/
noncomputable def neutralDistance {Ω : Type*} (X : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  (intergapLength X 0 ω : ℝ) + 1

/-- **Neutral overhang after boundary sharing**
`allocatedOverhang X Z ω = neutralDistance X ω + Z ω` for an arbitrary
real-valued function `Z`. It represents neutral overhang after boundary sharing
when `0 ≤ Z ω ≤` the other side's neutral distance, as assumed almost everywhere
in `neutral_overhang_bounds`. -/
noncomputable def allocatedOverhang {Ω : Type*} (X : ℕ → Ω → Bool)
    (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  neutralDistance X ω + Z ω

/-- **Signed excess of observed counts over the neutral prediction**
`excessCount H C ρ ℓmin = Σ_{ℓ ≥ ℓmin} (H ℓ - C * (1 - ρ) ^ ℓ)`:
the signed excess of observed counts over the neutral prediction
`neutralHistogram C ρ ℓ = C * (1 - ρ) ^ ℓ`. This is a `tsum` over all lengths,
with summands `0` below `ℓmin` and value `0` when the series is not summable. -/
noncomputable def excessCount (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval)
    (ℓmin : ℕ) : ℝ :=
  ∑' ℓ : ℕ, if ℓmin ≤ ℓ then H ℓ - neutralHistogram C ρ ℓ else 0

/-- **Indel-purified material in the tail**
`purifiedMass F c ℓmin = Σ_{ℓ ≥ ℓmin} F ℓ * (ℓ - c ℓ)`, a `tsum`
over the tail `ℓ ≥ ℓmin`, with summands `0` below the cutoff and value `0` when
the series is not summable. In `neutral_overhang_bounds` it represents
indel-purified material when `F` counts selection-attributed segments and `c`
is their mean neutral overhang. -/
noncomputable def purifiedMass (F c : ℕ → ℝ) (ℓmin : ℕ) : ℝ :=
  ∑' ℓ : ℕ, if ℓmin ≤ ℓ then F ℓ * ((ℓ : ℝ) - c ℓ) else 0

/-- Neutral overhang and bounds on indel-purified DNA, with `K = 1 / ρ`.
Independent per-site neutral indels give mean waiting distance `K` on each side
of an isolated functional segment, hence total overhang `2K`.

For dense clustering, `T`, `N` and `L` are real-valued mean quantities. The
boundary-free large-region idealization of `T ≫ K` is expressed by coverage
`T = N * L` and mean indel count `N = ρ * (1 - q) * T`, rather than an exact
identity for a finite random region. These give `L = K / (1 - q)`,
`q * T = N * (L - K)` and exactly `K` neutral sites per segment on average.

General clustering is modelled as
one full neutral waiting distance plus a measurable retained part of the other,
lying between zero and that other distance. The retained part may be random and
correlated with the waiting distances. Its mean overhang lies between `K` and
`2K`; zero retention gives dense sharing and full retention gives isolation.
All distances use the indel-inclusive convention, not the prerequisite's
failure count, whose mean is `(1 - ρ) / ρ`.

For the selection bounds, `F` counts selection-attributed long segments.
The attribution assumptions bracket `F` between the observed excess and that
excess minus the ancestral-repeat excess, after normalizing repeats to the
observed ungapped mass. Tail excesses are nonnegative and the repeat excess is
no larger than the observed excess, pointwise. The statistic's cutoff `ℓmin`
is independent of `2K` and may be `20`, as in the source's definition of `σ`.
Instead, the statement assumes the fit-supported condition that observed
excess `E`, normalized ancestral-repeat excess `A` and selection-attributed
counts `F` vanish whenever `ℓmin ≤ ℓ` and `(ℓ : ℝ) < 2 * K`. Thus removing
the isolated overhang leaves nonnegative lengths wherever excess contributes,
while both bounds use `intergapExcess` at the same cutoff `ℓmin`.
Counts and length-weighted counts are summable, and both ungapped masses are
positive. The conclusions bound actual `purifiedMass F c`, not just the two
excess statistics. The upper estimate attributes all excess to selection and
subtracts `K` per excess segment. The lower estimate subtracts the normalized
repeat excess and `2K` per remaining excess segment. Both estimates are attained
by the respective attribution and boundary-sharing extremes. These are bounds
within the stated idealized attribution model, not unconditional bounds on
arbitrary observed histograms.

Source: G. Lunter, C. P. Ponting and J. Hein, "Genome-wide identification of human
functional DNA using a neutral indel model" (2006), Results, "Bounds on Selection",
and Materials and Methods, "Contribution of neutral sites to long IGS",
https://doi.org/10.1371/journal.pcbi.0020005. -/
theorem_wanted neutral_overhang_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin 2 → ℕ → Ω → Bool)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (hρ₁ : (ρ : ℝ) < 1)
    (hmeas : ∀ (i : Fin 2) (n : ℕ), Measurable (X i n))
    (hindep : iIndepFun (fun j : Fin 2 × ℕ => X j.1 j.2) P)
    (hrate : ∀ (i : Fin 2) (n : ℕ), P.real {ω | X i n ω = true} = (ρ : ℝ)) :
    let K : ℝ := 1 / (ρ : ℝ)
    (∀ i : Fin 2, Integrable (neutralDistance (X i)) P ∧
      (∫ ω, neutralDistance (X i) ω ∂P) = K) ∧
    (Integrable (fun ω => neutralDistance (X 0) ω + neutralDistance (X 1) ω) P ∧
      (∫ ω, neutralDistance (X 0) ω + neutralDistance (X 1) ω ∂P) = 2 * K) ∧
    (∀ (T N L : ℝ) (q : unitInterval), 0 < T → 0 < N →
      0 < (q : ℝ) → (q : ℝ) < 1 → T = N * L →
      N = (ρ : ℝ) * (1 - (q : ℝ)) * T →
      L = K / (1 - (q : ℝ)) ∧ K < L ∧
      (q : ℝ) * T = N * (L - K) ∧ ((1 - (q : ℝ)) * T) / N = K) ∧
    (∀ (Z : Ω → ℝ), Measurable Z →
      (∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ neutralDistance (X 1) ω) →
      Integrable (allocatedOverhang (X 0) Z) P ∧
      K ≤ (∫ ω, allocatedOverhang (X 0) Z ω ∂P) ∧
      (∫ ω, allocatedOverhang (X 0) Z ω ∂P) ≤ 2 * K) ∧
    (∀ (H H_AR F : ℕ → ℝ) (C C_AR : ℝ) (ρ_AR : unitInterval)
      (ℓmin : ℕ) (Z : ℕ → Ω → ℝ),
      0 < C → 0 < C_AR → 0 < (ρ_AR : ℝ) → (ρ_AR : ℝ) < 1 →
      (∀ ℓ : ℕ, 0 ≤ H ℓ ∧ 0 ≤ H_AR ℓ) →
      Summable H → Summable H_AR →
      Summable (fun ℓ : ℕ => (ℓ : ℝ) * H ℓ) →
      Summable (fun ℓ : ℕ => (ℓ : ℝ) * H_AR ℓ) →
      0 < ungappedMass H → 0 < ungappedMass H_AR →
      1 ≤ ℓmin →
      (∀ ℓ : ℕ, Measurable (Z ℓ)) →
      (∀ ℓ : ℕ, ∀ᵐ ω ∂P, 0 ≤ Z ℓ ω ∧ Z ℓ ω ≤ neutralDistance (X 1) ω) →
      let M := ungappedMass H
      let M_AR := ungappedMass H_AR
      let E : ℕ → ℝ := fun ℓ => H ℓ - neutralHistogram C ρ ℓ
      let A : ℕ → ℝ := fun ℓ =>
        (M / M_AR) * (H_AR ℓ - neutralHistogram C_AR ρ_AR ℓ)
      let c : ℕ → ℝ := fun ℓ => ∫ ω, allocatedOverhang (X 0) (Z ℓ) ω ∂P
      (∀ ℓ : ℕ, ℓmin ≤ ℓ → (ℓ : ℝ) < 2 * K →
        E ℓ = 0 ∧ A ℓ = 0 ∧ F ℓ = 0) →
      (∀ ℓ : ℕ, ℓmin ≤ ℓ → 0 ≤ A ℓ ∧ A ℓ ≤ E ℓ) →
      (∀ ℓ : ℕ, ℓmin ≤ ℓ → E ℓ - A ℓ ≤ F ℓ ∧ F ℓ ≤ E ℓ) →
      let upper := intergapExcess H C ρ ℓmin - K * excessCount H C ρ ℓmin / M
      let lower := intergapExcess H C ρ ℓmin - intergapExcess H_AR C_AR ρ_AR ℓmin -
        2 * K * (excessCount H C ρ ℓmin / M - excessCount H_AR C_AR ρ_AR ℓmin / M_AR)
      Summable (fun ℓ : ℕ => if ℓmin ≤ ℓ then F ℓ * ((ℓ : ℝ) - c ℓ) else 0) ∧
      0 ≤ purifiedMass F c ℓmin ∧
      lower ≤ purifiedMass F c ℓmin / M ∧ purifiedMass F c ℓmin / M ≤ upper ∧
      ((∀ ℓ : ℕ, ℓmin ≤ ℓ → F ℓ = E ℓ) →
        (∀ ℓ : ℕ, ℓmin ≤ ℓ → Z ℓ =ᵐ[P] (fun _ => 0)) →
        purifiedMass F c ℓmin / M = upper) ∧
      ((∀ ℓ : ℕ, ℓmin ≤ ℓ → F ℓ = E ℓ - A ℓ) →
        (∀ ℓ : ℕ, ℓmin ≤ ℓ → Z ℓ =ᵐ[P] neutralDistance (X 1)) →
        purifiedMass F c ℓmin / M = lower))

end WantedExt.Biology.NeutralOverhangBoundsWanted
