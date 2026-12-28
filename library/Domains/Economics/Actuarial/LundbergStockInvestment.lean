/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.Process.Predictable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Ruin with investment in a drifted Brownian stock: the model

The compound-Poisson insurance reserve, the admissible predictable investment strategies,
the local Itô integral against Brownian motion, the reserve with investment in a stock whose
price follows a drifted Brownian motion, and the ruin probabilities under a strategy and over
all admissible strategies. The Lundberg-type bound for these ruin probabilities,
`WantedExt.Economics.LundbergStockInvestmentWanted.lundberg_stock_investment`, is proved in
`Domains.Economics.Actuarial.LundbergStockInvestment.LundbergBound`.

Source: J. Gaier, P. Grandits and W. Schachermayer, “Asymptotic ruin probabilities and optimal
investment”, Annals of Applied Probability 13(3):1054–1076 (2003),
https://doi.org/10.1214/aoap/1060202834, Section 2, (2)–(9).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Actuarial.LundbergStockInvestment

/-- **Compound-Poisson insurance reserve.**
The reserve is `x + c * t - ∑ i < N t, X i`; `X 0` is the first claim. -/
noncomputable def reserve {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (c x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + c * t - ∑ i ∈ Finset.range (N t ω), X i ω

/-- **Admissible predictable investment strategies.**
A strategy is strongly predictable for `F` and has almost surely finite
`∫₀ᵗ K(s)² ds` for each nonnegative real horizon `t`. -/
def Admissible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (K : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable F K ∧ ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
    (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (K s.toNNReal ω ^ 2)) < ∞

/-- **Local Itô integral against Brownian motion.**
Choose a process with continuous paths whose value at every fixed time is the limit
in probability of the Itô integrals of `max (-n) (min K n)`, as `n → ∞`.
If no such process exists, the value is the zero process. -/
noncomputable def localBrownianIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W K : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t ↦ J t ω) ∧
      ∀ t, TendstoInMeasure P
        (fun n : ℕ ↦ itoIntegral P F W
          (fun s ω ↦ max (-(n : ℝ)) (min (K s ω) (n : ℝ))) t) atTop (J t)
    then h.choose else fun _ _ ↦ 0

/-- **Insurance reserve with investment in a drifted Brownian stock.**
The invested reserve is `R(t, x) + a * ∫₀ᵗ K(s) ds + b * ∫₀ᵗ K(s) dW(s)`,
using `localBrownianIntegral` for the Brownian integral. -/
noncomputable def investedReserve {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W K : ℝ≥0 → Ω → ℝ) (c a b x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  reserve N X c x t ω + a * (∫ s in (0 : ℝ)..t, K s.toNNReal ω) +
    b * localBrownianIntegral P F W K t ω

/-- **Probability of ruin under an investment strategy.**
This is the extended nonnegative probability that invested wealth is strictly
negative at some nonnegative real time. -/
noncomputable def ruinProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W K : ℝ≥0 → Ω → ℝ) (c a b x : ℝ) : ℝ≥0∞ :=
  P {ω | ∃ t : ℝ≥0, investedReserve P F N X W K c a b x t ω < 0}

/-- **Optimal ruin probability over admissible investments.**
This is the infimum of the ruin probabilities over exactly the strategies
satisfying `Admissible P F`. -/
noncomputable def optimalRuinProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (c a b x : ℝ) : ℝ≥0∞ :=
  ⨅ K : {K : ℝ≥0 → Ω → ℝ // Admissible P F K},
    ruinProbability P F N X W K.val c a b x

end Actuarial.LundbergStockInvestment
