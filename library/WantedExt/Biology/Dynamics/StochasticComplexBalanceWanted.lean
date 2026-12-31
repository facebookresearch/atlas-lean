/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticComplexBalance
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Complex balanced distributions on an irreducible component

The target relates complex balanced stationary distributions on an irreducible component `Γ` of
a stochastic reaction network to weak reversibility of the `Γ`-network and, under mass action,
to complex balance of the deterministic `Γ`-system, and gives their product form.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.StochasticComplexBalance

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Biophysics.IrreducibleStateSpaces

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Complex balanced distribution on an irreducible component.** Let `N` be a reaction
network with finitely many species and reactions.

1. Let the intensities `lam` be nonnegative with `lam r x > 0` exactly when `N.src r ≤ x`, and
   let `Γ` be an irreducible component (`IsIrreducibleStateSpace N lam Set.univ Γ`: `Γ` is
   nonempty and, for every `x ∈ Γ`, the states reachable from `x` are exactly those of `Γ`). If
   `Γ` carries a complex balanced stationary distribution (`IsComplexBalancedStationaryOn`),
   then the `Γ`-network `gammaNetwork N Γ` (the reactions active somewhere on `Γ`) is weakly
   reversible.
2. Under mass action with positive rate constants `κ` (intensities `N.propensity κ`,
   `κ r ∏_s x_s! / (x_s - src_s)!`, zero unless `N.src r ≤ x`), let `Γ` be an irreducible
   component. Then `Γ` carries a complex balanced stationary distribution if and only if the
   deterministic `Γ`-system (the `Γ`-network with the rate constants `κ r` of its reactions) is
   complex balanced: some `c : S → ℝ`, positive at every species of `gammaSpecies N Γ`,
   satisfies `IsComplexBalanced` for it. In that case, for every complex balanced stationary
   distribution `π` on `Γ` and every such `c`, there is `M > 0` with
   `π x = M * ∏_{s ∈ gammaSpecies N Γ} c_s ^ x_s / x_s!` for all `x ∈ Γ`; since `π` sums to
   `1` and vanishes off `Γ`, `M` is the normalizing constant.

Source: D. Cappelletti and C. Wiuf, "Product-form Poisson-like distributions and complex
balanced reaction systems", SIAM J. Appl. Math. 76 (2016) 411–432, arXiv:1507.02195,
Theorem 4.3. -/
theorem_wanted complexBalancedDistribution_on_component (N : ReactionNetwork S ρ) :
    (∀ (lam : ρ → (S → ℕ) → ℝ) (Γ : Set (S → ℕ)), (∀ r x, 0 ≤ lam r x) →
      IsMassActionType N lam Set.univ → IsIrreducibleStateSpace N lam Set.univ Γ →
      (∃ π, IsComplexBalancedStationaryOn N lam Γ π) →
      (gammaNetwork N Γ).IsWeaklyReversible) ∧
    ∀ κ : ρ → ℝ, (∀ r, 0 < κ r) → ∀ Γ : Set (S → ℕ),
      IsIrreducibleStateSpace N (N.propensity κ) Set.univ Γ →
      ((∃ π, IsComplexBalancedStationaryOn N (N.propensity κ) Γ π) ↔
          ∃ c : S → ℝ, (∀ s ∈ gammaSpecies N Γ, 0 < c s) ∧
            (gammaNetwork N Γ).IsComplexBalanced (fun r => κ r.1) c) ∧
        ∀ π, IsComplexBalancedStationaryOn N (N.propensity κ) Γ π →
          ∀ c : S → ℝ, (∀ s ∈ gammaSpecies N Γ, 0 < c s) →
            (gammaNetwork N Γ).IsComplexBalanced (fun r => κ r.1) c →
            ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Γ,
              π x = M * ∏ s ∈ gammaSpecies N Γ, c s ^ x s / ((x s).factorial : ℝ)

end Domains.Biology.Dynamics.StochasticComplexBalance
