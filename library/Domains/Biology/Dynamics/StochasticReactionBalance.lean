/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AttractorsReachability
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-!
# Detailed balance of reactions and of the molecule-count chain

The deterministic model compares individual reactions. The chain compares states, so it
adds the propensities of all reactions that produce the same change in molecule counts.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.StochasticReactionBalance

open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open WantedExt.Biology.AttractorsReachabilityWanted (forwardReachable backwardReachable)

/-- Reaction network detailed balance (RNDB) for a finite mass-action network with rate
constants `k` and designated reverse reactions `rev`: at some strictly positive equilibrium
of the mass-action field, each reaction has the same rate as its reverse. -/
def HasReactionDetailedBalance {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (rev : ρ → ρ) : Prop :=
  ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.massActionField k c = 0 ∧
    ∀ r, N.rate k c r = N.rate k c (rev r)

/-- Markov chain detailed balance (MCDB) for a stochastic reaction network with finite
species and reaction sets. Apply the generator to the indicator of `y` to obtain `Q x y`,
the total rate from `x` to `y` off the diagonal. On each communicating class (states reachable
from one another by zero or more positive-rate steps), some strictly positive weight `π`
satisfies `π x * Q x y = π y * Q y x` for all pairs. Neither finite classes nor normalized
weights are required. -/
def HasChainDetailedBalance {S ρ : Type*} [Fintype S] [Fintype ρ]
    (M : StochasticCRN S ρ) : Prop :=
  let Q : Matrix (S → ℕ) (S → ℕ) ℝ := fun x y => M.generator (Pi.single y 1) x
  let step := fun x y => 0 < Q x y
  ∀ x₀ : S → ℕ,
    let C := forwardReachable step x₀ ∩ backwardReachable step x₀
    ∃ π : C → ℝ, (∀ x, 0 < π x) ∧ ProbabilityTheory.IsDetailedBalance π
      (Q.submatrix Subtype.val Subtype.val)

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- For a finite mass-action network with an involution reversing each reaction, equal
forward and reverse rates at a strictly positive concentration suffice for RNDB. -/
theorem HasReactionDetailedBalance.of_rate_eq {N : ReactionNetwork S ρ} {k : ρ → ℝ}
    {rev : ρ → ρ} (hrev : Function.Involutive rev) (hsrc : ∀ r, N.src (rev r) = N.prod r)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) (h : ∀ r, N.rate k c r = N.rate k c (rev r)) :
    HasReactionDetailedBalance N k rev := by
  refine ⟨c, hc, N.massActionField_eq_zero_of_isComplexBalanced ?_, h⟩
  intro z
  refine Finset.sum_equiv (Function.Involutive.toPerm rev hrev) (fun r => ?_) (fun r _ => h r)
  have hprod : N.prod (rev r) = N.src r := by rw [← hsrc, hrev r]
  simp [Function.Involutive.toPerm, hprod]

/-- A strictly positive weight in detailed balance with the full generator gives MCDB
on every communicating class of a stochastic network with finite species and reaction sets. -/
theorem HasChainDetailedBalance.of_isDetailedBalance {M : StochasticCRN S ρ}
    {π : (S → ℕ) → ℝ} (hπ : ∀ x, 0 < π x)
    (h : ProbabilityTheory.IsDetailedBalance π (fun x y => M.generator (Pi.single y 1) x)) :
    HasChainDetailedBalance M := by
  intro x₀
  exact ⟨fun x => π x.val, fun x => hπ x.val, fun x y => h x.val y.val⟩

end Domains.Biology.Dynamics.StochasticReactionBalance
