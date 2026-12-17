/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Renewal.Process
public import Mathlib.Data.Set.Card

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace MathlibExt.Probability.RenewalProcessesWanted

/-- **Renewal processes.** The measurable, nonnegative i.i.d. gaps of `p : RenewalProcess P`
with `P {ω | 0 < p.gap 0 ω} > 0` determine nondecreasing epochs starting at zero and tending
to infinity almost surely. Here `p.gap n` denotes the source's `X_{n+1}`, and
`PoissonProcess.arrivalTime p.gap n` is the sum of the first `n` gaps. The count includes
all indices `n ≥ 1` whose epochs lie in `[0, t]`, including repeated epochs and renewals at
zero, and excludes the distinguished epoch `t₀`. It is the greatest index with epoch at most
`t`; for strictly positive gaps it counts epochs in `(0, t]`. On exceptional paths with
infinitely many renewals by `t`, the natural-valued count defaults to zero.

The extended nonnegative mean can be infinite. The rate is its reciprocal, positive recurrence
means a finite positive mean, and null recurrence means infinite mean and zero rate.
Exponential gaps of rate `r > 0` have mean `1/r` and yield a Poisson counting process of rate `r`.

Source for the renewal assumptions, epochs, count, rate and recurrence terminology: K. Sigman, *Some
basic renewal theory: the renewal reward theorem*, IEOR 4106, Columbia University (2018), Section
1.1 and Remark 1, http://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf. The cited passages do
not prove the exponential-gap Poisson statement. The zero value for an infinite count is a
convention. -/
theorem_wanted renewalProcess_specification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : RenewalProcess P) :
    (∀ ω, PoissonProcess.arrivalTime p.gap 0 ω = 0 ∧
      Monotone (fun n => PoissonProcess.arrivalTime p.gap n ω) ∧
      ∀ n, PoissonProcess.arrivalTime p.gap (n + 1) ω -
        PoissonProcess.arrivalTime p.gap n ω = p.gap n ω) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n => PoissonProcess.arrivalTime p.gap n ω) atTop atTop ∧
      ∀ t : ℝ≥0,
        {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ t}.Finite ∧
        PoissonProcess.count p.gap t ω =
          {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ t}.ncard ∧
        (∀ n, PoissonProcess.arrivalTime p.gap n ω ≤ t ↔
          n ≤ PoissonProcess.count p.gap t ω) ∧
        ((∀ n, 0 < p.gap n ω) → PoissonProcess.count p.gap t ω =
          {n : ℕ | 1 ≤ n ∧ 0 < PoissonProcess.arrivalTime p.gap n ω ∧
            PoissonProcess.arrivalTime p.gap n ω ≤ t}.ncard)) ∧
    0 < p.meanGap ∧
    (0 ≤ p.rate ∧ ENNReal.ofReal p.rate = p.meanGap⁻¹) ∧
    (p.IsPositiveRecurrent ↔ 0 < p.meanGap ∧ p.meanGap < ⊤) ∧
    (p.IsNullRecurrent ↔ p.meanGap = ⊤) ∧
    (p.rate = 0 ↔ p.IsNullRecurrent) ∧
    (∀ r : ℝ≥0, 0 < r → HasLaw (p.gap 0) (expMeasure r) P →
      p.meanGap = ENNReal.ofReal (1 / (r : ℝ)) ∧ p.rate = (r : ℝ) ∧
      IsPoissonProcess (PoissonProcess.count p.gap) r P)

end MathlibExt.Probability.RenewalProcessesWanted
