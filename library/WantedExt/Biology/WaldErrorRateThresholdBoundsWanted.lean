/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.WaldInequalities

@[expose] public section

namespace WantedExt.Biology.WaldErrorRateThresholdBoundsWanted

open MeasureTheory

/-- Wald's SPRT error-rate threshold bounds for distinct mutually absolutely continuous
probability laws, with log-boundaries `a < 0 < b` and almost-sure termination under both laws.
Here the observations are i.i.d., as in `sprtTime`; terminal-event probabilities use the
infinite product observation laws. The acceptance events include finite stopping.
For Type I and Type II errors `α, β ∈ (0, 1)`, the bounds hold in both error-probability and
reciprocal-threshold form, and `α + β < 1`. If the stopped log-likelihood equals one of the
two boundaries almost surely under each law, both bounds are equalities and the boundaries
are the stated logarithms. This is the exact zero-overshoot case; no limiting process is assumed.

Sources: A. Wald, "Sequential tests of statistical hypotheses", Annals of Mathematical
Statistics 16(2) (1945), 117–186, §3, https://doi.org/10.1214/aoms/1177731118;
R. Bogacz, E. Brown, J. Moehlis, P. Holmes and J. D. Cohen, "The physics of optimal decision
making: a formal analysis of models of performance in two-alternative forced-choice tasks",
Psychological Review 113(4) (2006), 700–765, Appendix A, "Thresholds for the SPRT",
Eqs. (A7)–(A9), https://doi.org/10.1037/0033-295X.113.4.700. -/
public theorem_wanted sprt_errorRate_threshold_bounds
    {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hDistinct : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hFinite₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (hFinite₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
      sprtTime P₀ P₁ h₁₀ h₀₁ a b ω < ⊤)
    (α β : ℝ)
    (hα : α = (Measure.infinitePi (fun _ : ℕ => P₀)).real
      (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b))
    (hβ : β = (Measure.infinitePi (fun _ : ℕ => P₁)).real
      (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b))
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    α ≤ Real.exp (-b) * (1 - β) ∧
    β ≤ Real.exp a * (1 - α) ∧
    Real.exp b ≤ (1 - β) / α ∧
    β / (1 - α) ≤ Real.exp a ∧
    α + β < 1 ∧
    (∀ (hZero₀ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀),
        ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
          llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b)
      (hZero₁ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₁),
        ∀ n : ℕ, sprtTime P₀ P₁ h₁₀ h₀₁ a b ω = (n : WithTop ℕ) →
          llrSum P₀ P₁ h₁₀ h₀₁ n ω = a ∨ llrSum P₀ P₁ h₁₀ h₀₁ n ω = b),
      α = Real.exp (-b) * (1 - β) ∧
      β = Real.exp a * (1 - α) ∧
      b = Real.log ((1 - β) / α) ∧
      a = Real.log (β / (1 - α)))

end WantedExt.Biology.WaldErrorRateThresholdBoundsWanted
