/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.L1PhaseTransition.Noisy

/-! # Gaussian phase transition and a noisy fixed-signal bound -/

open Domains.Biology.StatisticalGenetics.L1PhaseTransition
open MeasureTheory Filter
open scoped Topology

@[expose] public section

namespace WantedExt.Biology.L1PhaseTransition

/-- Weak Gaussian basis-pursuit phase transition, for every deterministic sequence
of fixed signals in the proportional regime. Below the curve, recovery probability
converges to one; above it, uniqueness probability converges to zero. Nothing is
asserted at equality or for the uniform event over all supports and signs.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Theorem II and Proposition 4.5](https://arxiv.org/abs/1303.6672v2); Vattikuti et al., [PMC4078394, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/).

The limiting comparison uses `δ` against the cone threshold at ambient sparsity
`ρ*δ`. The finite-width `O(sqrt(p))` interval disappears under proportional scaling. -/
theorem_wanted gaussian_weak_phase (n p : ℕ → ℕ) (x : ∀ t, Fin (p t) → ℝ) (δ ρ : ℝ)
    (hδ : 0 < δ ∧ δ < 1) (hρ : 0 < ρ ∧ ρ < 1) (hp : Tendsto p atTop atTop)
    (hd : Tendsto (fun t => undersampling (n t) (p t)) atTop (𝓝 δ))
    (hs : Tendsto (fun t => relativeSparsity (support (x t)).card (n t)) atTop (𝓝 ρ)) :
    (coneThreshold (ρ * δ) < δ →
      Tendsto (fun t => successProbability (n := n t) (x t)) atTop (𝓝 1)) ∧
    (δ < coneThreshold (ρ * δ) →
      Tendsto (fun t => successProbability (n := n t) (x t)) atTop (𝓝 0))

/-- The fixed exact-sparse, positive-noise specialization of the revised Candès–Plan
Lasso theorem. The random rows are independent and isotropic with bounded coherence,
and the noise is independent Gaussian. The bound concerns coefficient error, not
complete selection of weak nonzero coefficients. The positive-noise convention avoids
replacing basis pursuit by unregularized least squares at zero penalty.

Source: Candès and Plan, [revised June 2011, Theorems 1.1–1.2 and §4.1](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf); Vattikuti et al., [PMC4078394, Proposition 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/).

The statement uses original units: the bound from normalized rows is rescaled back
using `tuning_normalized` and `minimizer_smul_iff`. The constants are numerical;
`Cβ` is `C₀*(1+β)` as in Theorem 1.1. -/
theorem_wanted noisy_fixed_signal :
    ∃ C > (0 : ℝ), ∃ C₀ ≥ (1 : ℝ),
      ∀ {n p : ℕ}, 0 < n → n ≤ p → ∀ (F : Measure (Fin p → ℝ)),
        IsProbabilityMeasure F → IsotropicRows F →
        ∀ (γ : ℝ), CoherenceBound F γ → ∀ (β σ : ℝ), 0 < β → 0 < σ →
        ∀ (x : Fin p → ℝ),
          let k := (support x).card
          0 < k → C₀ * (1 + β) * γ * k * Real.log p ≤ (n : ℝ) →
          noisyFactor n p k γ β ≤ Real.sqrt ((Real.log p) ^ 3) ∧
            1 - 6 / (p : ℝ) - 6 * Real.exp (-β) ≤
              (jointLaw n p F σ).real {w | GoodSample x γ β σ C w}

end WantedExt.Biology.L1PhaseTransition
