/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Robust confidence bounds for mean estimation

The bounds used in Robust UCB concern the two tails separately. We evaluate each event
under the product law of the observations, without choosing an ambient probability space.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Probability.Statistics

/-- A mean estimator assigns a real statistic to each positive sample size `n` and each
`δ ∈ (0, 1)`. The statistic must be measurable in the sample for each fixed `n` and `δ`.

Source: [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*
(§II, Assumption 1, p. 7712)][bubeck2013heavy] (not read; unverified) -/
structure MeanEstimator where
  /-- Estimate from the `n` observations at level `δ`. -/
  estimate : (n : ℕ+) → Set.Ioo (0 : ℝ) 1 → (Fin n → ℝ) → ℝ
  /-- Measurability in the observations. -/
  measurable_estimate : ∀ n δ, Measurable (estimate n δ)

/-- A mean estimator satisfies the robust confidence bound for a real probability law `P`
if `P` has finite mean `μ`, `0 < ε ≤ 1`, `c > 0`, `v > 0`, and the following holds for every
`n ≥ 1` and `0 < δ < 1`. For `n` independent draws from `P`, the estimate is at most `μ + r`
with probability at least `1 - δ`, and `μ` is at most the estimate plus `r` with probability
at least `1 - δ`, where `r = v^(1/(1+ε)) (c log(1/δ) / n)^(ε/(1+ε))`.

Source: [S. Bubeck, N. Cesa-Bianchi and G. Lugosi, *Bandits With Heavy Tail*
(§II, Assumption 1, p. 7712)][bubeck2013heavy] (not read; unverified) -/
def MeanEstimator.HasRobustConfidenceBound (est : MeanEstimator) (P : Measure ℝ)
    (ε c v : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Integrable id P ∧ ε ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < c ∧ 0 < v ∧
    ∀ (n : ℕ+) (δ : Set.Ioo (0 : ℝ) 1),
      let μ := ∫ x, x ∂P
      let r := v ^ (1 / (1 + ε)) *
        (c * Real.log (1 / δ.val) / (n.val : ℝ)) ^ (ε / (1 + ε))
      let sample := Measure.pi fun _ : Fin n => P
      1 - δ.val ≤ sample.real {x | est.estimate n δ x ≤ μ + r} ∧
      1 - δ.val ≤ sample.real {x | μ ≤ est.estimate n δ x + r}

end MathlibExt.Probability.Statistics
