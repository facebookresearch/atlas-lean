/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.IrreducibleStateSpaces
public import Domains.Biology.Biophysics.ProductFormStationary
public import Domains.Biology.Dynamics.FeinbergDecomposition
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Complex balanced stationary distributions on irreducible components

A reaction network `N` with species `S` and reactions `ρ` is modelled stochastically by a
continuous-time Markov chain on `ℕ^S` that moves from `x` to `x - src r + prod r` at rate
`lam r x` for each reaction `r`. A reaction is active on a state `x` when its source complex
fits into `x`, `N.src r ≤ x`.

* `IsActiveOn N Γ r`: reaction `r` is active on some state of the set `Γ`.
* `gammaNetwork N Γ`: the `Γ`-network, made of the reactions active somewhere on `Γ`, and
  `gammaSpecies N Γ`: the species occurring in its complexes.
* `IsComplexBalancedStationaryOn N lam Γ π`: `π` is a stationary probability distribution
  vanishing off `Γ` such that, at every complex `y'` of the `Γ`-network and every `x ∈ Γ`, the
  probability flux of the `Γ`-network reactions into `x` with product `y'` equals the flux out
  of `x` of those with source `y'`.
* `IsStochasticallyComplexBalanced N lam`: some irreducible component on which every reaction
  is active carries such a distribution.

Irreducible components are the sets `Γ` with `IsIrreducibleStateSpace N lam Set.univ Γ`
(`Domains.Biology.Biophysics.IrreducibleStateSpaces`). When `lam r x > 0` exactly for
`N.src r ≤ x` (`IsMassActionType N lam Set.univ`), this says that `Γ` is nonempty and that, for
every `x ∈ Γ`, a state is reachable from `x` by a finite sequence of reactions, each active on
the state where it occurs, exactly when it lies in `Γ`. Stationarity is the global master
equation `IsStationaryMeasure` of `Domains.Biology.Biophysics.ProductFormStationary`.

## References

* D. Cappelletti and C. Wiuf, "Product-form Poisson-like distributions and complex balanced
  reaction systems", SIAM J. Appl. Math. 76 (2016) 411–432, arXiv:1507.02195, Sections 2
  and 4.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.StochasticComplexBalance

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Biophysics.IrreducibleStateSpaces
open WantedExt.Biology.ProductFormStationaryWanted (IsStationaryMeasure)
open WantedExt.Biology.FeinbergDecompositionWanted (subnetwork)

variable {S ρ : Type*}

/-- Reaction `r` of `N` is active somewhere on the set of states `Γ`: its source complex fits
into some state of `Γ`, `N.src r ≤ x` for some `x ∈ Γ`. -/
def IsActiveOn (N : ReactionNetwork S ρ) (Γ : Set (S → ℕ)) (r : ρ) : Prop :=
  ∃ x ∈ Γ, N.src r ≤ x

/-- The `Γ`-network of `N`: the reactions of `N` active somewhere on `Γ`, with their source and
product complexes. It is the block `True` of `subnetwork` for the predicate `IsActiveOn N Γ`,
so its reactions are the `r` with `IsActiveOn N Γ r = True`. The species type `S` is kept; the
species that occur in its complexes are `gammaSpecies N Γ`. -/
def gammaNetwork (N : ReactionNetwork S ρ) (Γ : Set (S → ℕ)) :
    ReactionNetwork S {r // IsActiveOn N Γ r = True} :=
  subnetwork N (IsActiveOn N Γ) True

/-- With finitely many reactions, the `Γ`-network has finitely many reactions. -/
noncomputable instance instFintypeGammaReaction [Fintype ρ] {N : ReactionNetwork S ρ}
    {Γ : Set (S → ℕ)} : Fintype {r // IsActiveOn N Γ r = True} := by
  classical
  exact Subtype.fintype _

/-- The species of the `Γ`-network: the species with a nonzero coefficient in the source or the
product complex of some reaction of `N` active somewhere on `Γ`. -/
noncomputable def gammaSpecies [Fintype S] (N : ReactionNetwork S ρ) (Γ : Set (S → ℕ)) :
    Finset S := by
  classical
  exact Finset.univ.filter fun s => ∃ r, IsActiveOn N Γ r ∧ (N.src r s ≠ 0 ∨ N.prod r s ≠ 0)

/-- `π` is a complex balanced stationary distribution on `Γ` for the intensities `lam`
(`lam r x` is the rate of reaction `r` at state `x`). It asks four things:

* `π` is a nonnegative solution of the global master equation on all of `ℕ^S`
  (`IsStationaryMeasure N lam π`);
* `π` sums to `1`;
* `π x = 0` for every `x ∉ Γ`;
* complex balance: for every complex `y'` of the `Γ`-network and every `x ∈ Γ`, the sum, over the
  reactions `r` active somewhere on `Γ` with product `y'`, of
  `π (x - y' + src r) * lam r (x - y' + src r)` equals `π x` times the sum of `lam r x` over the
  reactions `r` active somewhere on `Γ` with source `y'`.

The state `x - y' + src r` is `N.unfire r x`. Inflow terms are summed only when `y' ≤ x`, the
only case in which `x - y' + src r` is a state of `ℕ^S` into which `src r` fits; for intensities
that are nonnegative and positive exactly when the source complex fits, the omitted terms are
zero. -/
def IsComplexBalancedStationaryOn [Fintype ρ] (N : ReactionNetwork S ρ)
    (lam : ρ → (S → ℕ) → ℝ) (Γ : Set (S → ℕ)) (π : (S → ℕ) → ℝ) : Prop := by
  classical
  exact IsStationaryMeasure N lam π ∧ HasSum π 1 ∧ (∀ x ∉ Γ, π x = 0) ∧
    ∀ y' ∈ (gammaNetwork N Γ).complexes, ∀ x ∈ Γ,
      ∑ r ∈ Finset.univ.filter (fun r => IsActiveOn N Γ r ∧ N.prod r = y' ∧ y' ≤ x),
          π (N.unfire r x) * lam r (N.unfire r x) =
        π x * ∑ r ∈ Finset.univ.filter (fun r => IsActiveOn N Γ r ∧ N.src r = y'), lam r x

/-- The stochastic system `(N, lam)` is stochastically complex balanced: some irreducible
component `Γ` (`IsIrreducibleStateSpace N lam Set.univ Γ`) is positive, that is, every reaction
of `N` is active somewhere on `Γ`, so that the `Γ`-network has all the reactions of `N`, and `Γ`
carries a complex balanced stationary distribution. -/
def IsStochasticallyComplexBalanced [Fintype ρ] (N : ReactionNetwork S ρ)
    (lam : ρ → (S → ℕ) → ℝ) : Prop :=
  ∃ Γ : Set (S → ℕ), IsIrreducibleStateSpace N lam Set.univ Γ ∧ (∀ r, IsActiveOn N Γ r) ∧
    ∃ π, IsComplexBalancedStationaryOn N lam Γ π

end Domains.Biology.Dynamics.StochasticComplexBalance
