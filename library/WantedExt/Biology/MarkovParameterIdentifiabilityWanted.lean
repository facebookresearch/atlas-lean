/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.MarkovParametersWanted

/-!
# Finite Markov-parameter criterion for LTI structural identifiability

The criterion tests injectivity on the entire parameter domain, not just uniqueness
for almost every parameter as in `StructGloballyIdentifiable`.
-/

namespace WantedExt.Biology.MarkovParametersWanted

open WantedExt.Biology.LtiTransferIdentifiabilityWanted

/-- **Finite Markov-parameter criterion.** Let `S` be a real linear time-invariant system
with `n` states, `m` inputs, `k` outputs and parameters in an open set `Θ ⊆ ℝᵖ`.
For any two parameters in `Θ`, the impulse responses `C exp(t A) B` agree at every `t ≥ 0`
if and only if the matrices `Mᵣ = C Aʳ B` agree for every `0 ≤ r < 2n`.

If the initial state is zero throughout `Θ`, then for each `τ > 0` the following are
equivalent:
* For every `θ ∈ Θ`, the only parameter in `Θ` giving the same output trajectories as `θ`
  for all continuous inputs on `[0, τ]` is `θ` itself.
* The map `θ ↦ (M₀(θ), …, M_{2n−1}(θ))` is injective on `Θ`.

The tuple is empty when `n = 0`. No polynomial dependence of the system matrices on `θ`
is assumed.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998 (Lemma 2.7.13 and (2.28), p. 50; §6.5, p. 284; Corollaries 6.5.6 and
6.6.3, pp. 285 and 291)][sontag1998mathematical]. The book indexes `Mᵣ` by `r + 1` and
proves the finite determinacy of the Markov sequence. The second part, the pointwise
identifiability test with the continuous inputs and fixed observation interval of
`transferInvariants_complete`, is derived here from the first part; the cited passages do not
state it in this form. -/
theorem_wanted finite_markov_parameter_criterion {n m k p : ℕ} (S : LTIStructure n m k p) :
    (∀ θ ∈ S.Theta, ∀ θ' ∈ S.Theta,
      (∀ t : ℝ, 0 ≤ t → impulseResponse S θ t = impulseResponse S θ' t) ↔
        ∀ r : ℕ, r < 2 * n → markovParameter S θ r = markovParameter S θ' r) ∧
    ((∀ θ ∈ S.Theta, S.x0 θ = 0) → ∀ τ : ℝ, 0 < τ →
      ((∀ θ ∈ S.Theta, indistinguishableSet S τ θ = {θ}) ↔
        Set.InjOn (fun θ (r : Fin (2 * n)) => markovParameter S θ r) S.Theta))

end WantedExt.Biology.MarkovParametersWanted
