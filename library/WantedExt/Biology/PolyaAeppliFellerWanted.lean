/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.PolyaAeppliFeller

/-!
# Pólya–Aeppli law of ancestor numbers in a Feller diffusion

The two-time branching family measure records both whole-population and sample ancestry.
-/

@[expose] public section

namespace WantedExt.Biology.PolyaAeppliFellerWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

/-- **Pólya–Aeppli law of Feller ancestors.** For every real drift `α`, initial mass `x₀ > 0`,
and `0 < s ≤ t`, the whole-population ancestor count at time `t - s` is almost surely finite
and has the geometric compound Poisson law with parameters `ν = x₀ μ(t; α)` and
`p = (exp(α s) - exp(α t)) / (1 - exp(α t))`. At `α = 0` the parameters are `2 x₀ / t`
and `1 - s / t`. At `s = t` the founders count is Poisson with rate `x₀ μ(t; α)`.
Conditional on survival to time `t` (positive total descendant mass), for a positive
sample size `n` and `1 ≤ j ≤ n`, the sample ancestor probability is
`n! * choose(n - 1, j - 1)` times the sum over all `k ≥ j` of
`choose(k, j) / k.ascFactorial n * P(A∞ = k | A∞ > 0)`.

The sampling argument uses Dirichlet–multinomial conjugacy as formalized by
`ProbabilityTheory.withDensity_prod_pow_dirichletMeasure`.

Source: Conrad J. Burden and Robert C. Griffiths, "Coalescence and sampling distributions for
Feller diffusions", Theoretical Population Biology 155 (2024), 67–76,
https://doi.org/10.1016/j.tpb.2023.12.001. Numbering follows arXiv:2210.12894v2,
https://arxiv.org/abs/2210.12894v2, Definition 1, Theorem 1, Lemma 1 and Theorem 2. -/
theorem_wanted feller_ancestor_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0) (F : Ω → FiniteMeasure ℝ)
    (α x₀ s t : ℝ) (hx₀ : 0 < x₀) (hs : 0 < s) (hst : s ≤ t)
    (hfeller : IsFellerFamilyLaw P X F α x₀ (t - s) s) :
    (∀ᵐ ω ∂P, (ancestorLabels (F ω)).Finite) ∧
    (∃ p : unitInterval, (p : ℝ) = fellerP α s t ∧
      HasLaw (fun ω => wholeAncestorCount (F ω))
        (polyaAeppliMeasure (Real.toNNReal (x₀ * fellerMu α t)) p) P) ∧
    (s = t → HasLaw (fun ω => wholeAncestorCount (F ω))
      (poissonMeasure (Real.toNNReal (x₀ * fellerMu α t))) P) ∧
    (∀ n : ℕ, 0 < n → ∀ j : ℕ, 1 ≤ j → j ≤ n →
      sampleAncestorProb P F n j =
        (n.factorial : ℝ≥0∞) * ((n - 1).choose (j - 1) : ℝ≥0∞) *
          ∑' k : ℕ, if j ≤ k then
            (k.choose j : ℝ≥0∞) / (k.ascFactorial n : ℝ≥0∞) *
              (cond P {ω | 0 < wholeAncestorCount (F ω)})
                {ω | wholeAncestorCount (F ω) = k}
          else 0)

end WantedExt.Biology.PolyaAeppliFellerWanted
