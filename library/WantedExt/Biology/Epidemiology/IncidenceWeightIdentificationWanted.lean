/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.IncidenceWeightIdentification

/-!
# Existence of optimal incidence weights in a diffusive SIR model

Mehdaoui and Tilioua's existence theorem for the identification of the weights of a convex
mixture of incidence functions in the diffusive SIR model of
`Domains.Biology.Epidemiology.IncidenceWeightIdentification`: the regularized least-squares cost
has a minimizer over the simplex of weights.

## References

* M. Mehdaoui and M. Tilioua, "A note on quantifying the contributions of incidence functions in
  spatio-temporal epidemic models", arXiv:2509.09301 (2025),
  <https://doi.org/10.48550/arXiv.2509.09301>, problem formulation and Theorem 3.1 (Section 3).
  Published version: Acta Biotheoretica 74 (2026), 1, <https://doi.org/10.1007/s10441-025-09512-5>.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex)
open Domains.Biology.Epidemiology.IncidenceWeightIdentification

@[expose] public section

namespace WantedExt.Biology.Epidemiology.IncidenceWeightIdentificationWanted

/-- **Existence of optimal incidence weights** (Mehdaoui and Tilioua, Theorem 3.1). Let the model
`M` satisfy `M.Assumptions`: `N ∈ {1, 2, 3}`, `Ω ⊂ ℝᴺ` a smooth bounded domain, `T > 0`,
`d₁, d₂, d₃, γ > 0`, candidate incidence functions `f₁, …, f_m` that are nonnegative and
continuously differentiable on `[0, ∞)²` with `fᵢ(0, I) = fᵢ(S, 0) = 0` for `S, I ≥ 0`, and
nonnegative Neumann-`H²` initial data `S₀, I₀, R₀`. Let `m ≥ 1`, let the observations
`S^ob, I^ob` lie in `L²(Q)`, and let `σ > 0`. Let `F` assign to every weight vector `θ` in the
simplex `U_ad = {θ ∈ ℝᵐ : θᵢ ≥ 0, ∑ᵢ θᵢ = 1}` (`simplex m`) a strong solution
`F θ = (S_θ, I_θ, R_θ)` of the state system (`M.IsStrongSolution θ`). Then the cost
`J(θ) = ∫_Q (S_θ - S^ob)² + ∫_Q (I_θ - I^ob)² + σ/2 ∑ᵢ θᵢ²` (`M.cost`) has a global minimizer
`θ*` on `U_ad`.

The source takes as known that every `θ ∈ U_ad` has a unique global strong solution, bounded in
`L²(0, T; H²) ∩ L^∞(0, T; H¹) ∩ L^∞(Q)` uniformly in `θ`; the statement assumes only that `F`
picks a strong solution for each `θ ∈ U_ad`, and no uniqueness or uniform bound. The hypothesis
`m ≥ 1` is implicit in the source: for `m = 0` the simplex is empty and there is no minimizer.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation and Theorem 3.1
(Section 3). -/
public theorem_wanted exists_optimal_incidence_weights {N m : ℕ} (M : Model N m)
    (hM : M.Assumptions) (hm : 0 < m) {Sob Iob : E N × ℝ → ℝ}
    (hSob : MemLp Sob 2 (volume.restrict M.Q)) (hIob : MemLp Iob 2 (volume.restrict M.Q))
    {σ : ℝ} (hσ : 0 < σ)
    (F : (Fin m → ℝ) → (E N × ℝ → ℝ) × (E N × ℝ → ℝ) × (E N × ℝ → ℝ))
    (hF : ∀ θ ∈ simplex m, M.IsStrongSolution θ (F θ).1 (F θ).2.1 (F θ).2.2) :
    ∃ θstar ∈ simplex m,
      IsMinOn (fun θ => M.cost Sob Iob σ θ (F θ).1 (F θ).2.1) (simplex m) θstar

end WantedExt.Biology.Epidemiology.IncidenceWeightIdentificationWanted
