/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MinimalCTMC

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

open scoped Classical in
/-- **Last-jump identity for a minimal chain.**

For a stable conservative rate matrix `Q` on a nonempty countable discrete state space, with
finite exit rates `q j = -Q j j`, the transition probabilities `p i j t` of the minimal chain
satisfy, for all states `i`, `j` and every time `t ≥ 0`,
`p i j t = 1_{i = j} e^{-q j t} + ∫_0^t e^{-q j (t - s)} ∑_{k ≠ j} p i k s Q k j ds`.

The measures `μ i` have the minimal jump-and-holding-time input law started at `i`, and
`p i j t` is the probability that the minimal chain's path is at the original state `j` at
time `t`, so the cemetery state after explosion is excluded. Real time is converted with
`Real.toNNReal`. Probabilities, the rate series and the integral are taken in `ℝ≥0∞`: the
integral is the nonnegative Lebesgue integral over `[0, t]`. Neither non-explosion nor a
uniform bound on the exit rates is assumed.

Source: J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §2.8, proof of
Theorem 2.8.6, equations (2.6)–(2.7). -/
theorem_wanted minimalCTMC_lastJump_identity {I : Type*}
    [Nonempty I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0)
    (h_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (h_diagonal : ∀ i, (q i : ℝ) = -Q i i)
    (h_conservative : ∀ i, HasSum (fun j : {j : I // j ≠ i} => Q i j) (q i : ℝ))
    (μ : I → Measure ((ℕ → I) × (ℕ → ℝ≥0∞)))
    (h_input : ∀ i, HasMinimalCTMCInputLaw Q q
      (⟨Measure.dirac i, inferInstance⟩ : ProbabilityMeasure I) (μ i)) :
    let p : I → I → ℝ → ℝ≥0∞ := fun i j t =>
      μ i {ω | minimalCTMCPath ω t.toNNReal = Sum.inl j}
    ∀ i j t, 0 ≤ t →
      p i j t =
        (if i = j then ENNReal.ofReal (Real.exp (-((q j : ℝ) * t))) else 0) +
          ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-((q j : ℝ) * (t - s)))) *
            ∑' k : {k : I // k ≠ j}, p i k s * ENNReal.ofReal (Q k j)

end ProbabilityTheory
