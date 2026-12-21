/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ThinnedPoissonRenewal

/-!
# Reporting bias in renewal estimates of the reproduction number

The naive estimate uses `reportedExposure` with reporting fraction one. The corrected
estimate divides each observation by the reporting fraction on the day it was recorded.
-/

@[expose] public section

namespace WantedExt.Biology.ThinnedPoissonRenewalWanted

open scoped NNReal

/-- **Effect of a change in reporting on the reproduction number estimate.**
Let `M` be nonnegative observations and `q` positive reporting fractions on days `0` through
`T`. For a serial interval distribution on `1, …, k`, assume both total exposures are positive.
Constant reporting gives the same ratio of cases to exposure with or without correction.

If all serial intervals are one day, the naive denominator counts cases on days `0, …, T-1`.
Suppose reporting changes from `q₁` to `q₂` just after day `tc`, where `1 ≤ tc < T`.
Split the observed numerator into `A, B` and denominator into `C, D` at the end of day `tc`.
With `r = q₂ / q₁` and `E = M T * A + M 0 * B`, the corrected estimate minus the naive one is
`(1 - r) * E / ((C + D) * (r * C + D))`. For `E > 0`, better reporting makes the naive
estimate larger than the corrected one and worse reporting makes it smaller. For `E = 0`
they agree. The denominator including day `T-1` and the strictness condition follow the
ATLAS page's corrections to Proposition 2.

Source: [L. F. White and M. Pagano, *Reporting errors in infectious disease outbreaks, with an
application to Pandemic Influenza A/H1N1* (Methods, equation (3), Propositions 1 and 2, and
Appendix) (not read; unverified)][white2010reporting]. -/
theorem_wanted naiveReproductionNumberBias (T k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ)
    (hp : ∑ j ∈ Finset.Icc 1 k, p j = 1)
    (hM : ∀ t ≤ T, 0 ≤ M t) (hq : ∀ t ≤ T, 0 < q t)
    (hNaive : 0 < ∑ t ∈ Finset.Icc 1 T, reportedExposure k p M (fun _ => 1) t)
    (hCorrected : 0 < ∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t) :
    let Rhat := (∑ t ∈ Finset.Icc 1 T, M t) /
      (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M (fun _ => 1) t)
    let Rtilde := (∑ t ∈ Finset.Icc 1 T, M t / q t) /
      (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t)
    ((∀ t ≤ T, q t = q 0) → Rhat = Rtilde) ∧
    (p 1 = 1 →
      Rhat = (∑ t ∈ Finset.Icc 1 T, M t) / (∑ t ∈ Finset.Icc 1 T, M (t - 1)) ∧
      ∀ (tc : ℕ) (q₁ q₂ : ℝ), 1 ≤ tc → tc < T →
        (∀ t ≤ T, q t = if t ≤ tc then q₁ else q₂) →
        let A := ∑ t ∈ Finset.Icc 1 tc, M t
        let B := ∑ t ∈ Finset.Ioc tc T, M t
        let C := ∑ t ∈ Finset.Icc 0 tc, M t
        let D := ∑ t ∈ Finset.Ioo tc T, M t
        let r := q₂ / q₁
        let E := M T * A + M 0 * B
        Rtilde - Rhat = (1 - r) * E / ((C + D) * (r * C + D)) ∧
        (0 < E → (q₁ < q₂ → Rtilde < Rhat) ∧ (q₂ < q₁ → Rhat < Rtilde)) ∧
        (E = 0 → Rtilde = Rhat))

end WantedExt.Biology.ThinnedPoissonRenewalWanted
