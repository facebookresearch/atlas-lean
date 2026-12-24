/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GumbelLogitChoice

/-!
# Tests for logit choice probabilities from Gumbel shocks

For independent Gumbel shocks on a finite nonempty set of alternatives, the choice probabilities
sum to $1$, each of two alternatives of equal utility is the unique maximizer with probability
$1/2$, a maximizer exists almost surely, and both conclusions hold without the hypothesis
$\sigma > 0$.
-/

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.GumbelLogitChoice

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype K]
  [Nonempty K] {σ : ℝ}

/-- For a finite nonempty set of alternatives, the probabilities that each alternative is the
unique maximizer sum to $1$. -/
example (v : K → ℝ) (hσ : 0 < σ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    ∑ k, P.real {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} = 1 := by
  simp_rw [(logit_choice_probabilities_of_gumbel v hσ ε hmeas hind hcdf).2]
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun l _ => exp_pos _) Finset.univ_nonempty).ne']

/-- Each of two alternatives of equal utility is the unique maximizer with probability $1/2$. -/
example (hσ : 0 < σ) (ε : Fin 2 → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (k : Fin 2) :
    P.real {ω | ∀ l, l ≠ k → (0 : ℝ) + ε l ω < 0 + ε k ω} = 1 / 2 := by
  rw [(logit_choice_probabilities_of_gumbel (fun _ => (0 : ℝ)) hσ ε hmeas hind hcdf).2 k]
  simp

/-- For a finite nonempty set of alternatives, almost surely some alternative maximizes the
utilities. -/
example (v : K → ℝ) (hσ : 0 < σ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    ∀ᵐ ω ∂P, ∃ k, ∀ l, v l + ε l ω ≤ v k + ε k ω := by
  filter_upwards [(logit_choice_probabilities_of_gumbel v hσ ε hmeas hind hcdf).1] with ω hω
  exact hω.exists

/-- For a finite nonempty set of alternatives and without the hypothesis $\sigma > 0$, almost
surely the maximizer is unique, and each alternative is the unique maximizer with its logit
probability. -/
example (v : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    (∀ᵐ ω ∂P, ∃! k, ∀ l, v l + ε l ω ≤ v k + ε k ω) ∧
      ∀ k, P.real {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
        exp (v k / σ) / ∑ l, exp (v l / σ) :=
  logit_choice_of_gumbelCDF v ε hmeas hind hcdf

end MathlibExtTest.Probability.GumbelLogitChoice
