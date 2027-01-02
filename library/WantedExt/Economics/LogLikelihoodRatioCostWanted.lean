/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.LogLikelihoodRatioCost

/-!
# Characterization of log-likelihood-ratio information costs

A nonnegative information cost function on the experiments with finite log-likelihood-ratio moments
satisfies Blackwell invariance, additivity, dilution linearity and, for some `N ≥ 1`, uniform
continuity for `d_N` if and only if it is a nonnegative combination of the Kullback–Leibler
divergences between the state distributions of distinct states; the coefficients `βᵢⱼ` with `i ≠ j`
are unique.

## References

* [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant Marginal
  Costs* (Theorem 1)][pomatto2023cost]
-/

@[expose] public section

namespace Domains.Economics.LogLikelihoodRatioCost

universe u v

/-- **Characterization of log-likelihood-ratio information costs.** A cost function `C`, with
`0 ≤ C μ` on the experiments `μ` of `𝓔`, satisfies Axioms 1–4 if and only if there are
`βᵢⱼ ≥ 0`, one for each ordered pair `i ≠ j` of states, with
`C μ = ∑ᵢ ∑_{j ≠ i} βᵢⱼ ∫ log (dμᵢ/dμⱼ) dμᵢ` for every experiment `μ` of `𝓔`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Theorem 1)][pomatto2023cost]. -/
public theorem_wanted satisfiesAxioms_iff_exists_hasLLRRepresentation {Θ : Type v} [Fintype Θ]
    [DecidableEq Θ] (C : Experiment.{u} Θ → ℝ) (hC : ∀ μ : Experiment.{u} Θ, μ.HasFiniteMoments →
      0 ≤ C μ) :
    SatisfiesAxioms C ↔
      ∃ β : Θ → Θ → ℝ, (∀ i j, i ≠ j → 0 ≤ β i j) ∧ HasLLRRepresentation C β

/-- **The coefficients of a log-likelihood-ratio cost are unique.** If `C` has the representation
`C μ = ∑ᵢ ∑_{j ≠ i} βᵢⱼ D_KL (μᵢ ‖ μⱼ)` on `𝓔` for two families of coefficients `β` and `β'`,
then `βᵢⱼ = β'ᵢⱼ` for all `i ≠ j`.

Source: [L. Pomatto, P. Strack and O. Tamuz, *The Cost of Information: The Case of Constant
Marginal Costs* (Theorem 1, uniqueness of the coefficients)][pomatto2023cost]. -/
public theorem_wanted eq_of_hasLLRRepresentation {Θ : Type v} [Fintype Θ] [DecidableEq Θ]
    (C : Experiment.{u} Θ → ℝ) (β β' : Θ → Θ → ℝ) (h : HasLLRRepresentation C β)
    (h' : HasLLRRepresentation C β') (i j : Θ) (hij : i ≠ j) : β i j = β' i j

end Domains.Economics.LogLikelihoodRatioCost
