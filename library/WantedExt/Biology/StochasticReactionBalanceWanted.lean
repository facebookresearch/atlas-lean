/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import Domains.Biology.Dynamics.StochasticReactionBalance
public import Mathlib.Data.Fin.VecNotation

/-!
# Detailed balance for stochastic reaction networks
-/

@[expose] public section

namespace WantedExt.Biology.StochasticReactionBalance

open Domains.Biology.Dynamics.StochasticReactionBalance
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open MathlibExt.Biology.Dynamics.StochasticCRNLLN (reactionVector)
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration (massAction)

/-- **Reaction network and Markov chain detailed balance.** Consider finitely many species and
reactions, with positive rate constants `k` and an involution `rev` exchanging the source and
product of each reaction. Write `u r` for the product minus the source and `K r` for the ratio
of the rate constant of `r` to that of its reverse. RNDB asks for a positive steady state with
equal forward and reverse rates. MCDB asks for positive weights balancing the two directions
of each transition within each communicating class of the stochastic mass-action chain on
molecule counts, using falling-factorial propensities.

1. RNDB is equivalent to the conjunction of two conditions: equal reaction vectors give equal
   ratios, and the product of the ratios is one for every finite sequence of reactions whose
   vectors sum to zero. Each occurrence of a vector can use any reaction with that vector;
   repetitions are allowed and the empty product is one.
2. RNDB implies MCDB.
3. If each reaction vector occurs just once, RNDB and MCDB are equivalent.
4. For `2A ⇌ A + B ⇌ 2B`, order the rates as `k₂, k₋₂, k₃, k₋₃` (right then left for each
   pair). RNDB implies `k₂ / k₋₂ = k₃ / k₋₃`, but MCDB holds for all four positive rates.

Source: [Badal Joshi, *A detailed balanced reaction network is sufficient but not necessary
for its Markov chain to be detailed balanced* (numbering of arXiv:1312.4196, Theorems 4.3,
5.9 and 5.10 and Table 1 in §2)][joshi2015detailed] (not read; unverified). -/
theorem_wanted reactionNetworkDetailedBalance :
    (∀ {S ρ : Type*} [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
        (k : ρ → ℝ) (hk : ∀ r, 0 < k r) (rev : ρ → ρ),
      Function.Involutive rev → (∀ r, N.src (rev r) = N.prod r) →
      let u := reactionVector N
      let K := fun r => k r / k (rev r)
      let rndb := HasReactionDetailedBalance N k rev
      let mcdb := HasChainDetailedBalance (massAction N k fun r => (hk r).le)
      (rndb ↔ (∀ r s, u r = u s → K r = K s) ∧
        ∀ (n : ℕ) (r : Fin n → ρ), ∑ i, u (r i) = 0 → ∏ i, K (r i) = 1) ∧
      (rndb → mcdb) ∧
      (Function.Injective u → (rndb ↔ mcdb))) ∧
    (∀ (k : Fin 4 → ℝ) (hk : ∀ r, 0 < k r),
      let N : ReactionNetwork (Fin 2) (Fin 4) :=
        { src := ![![2, 0], ![1, 1], ![1, 1], ![0, 2]]
          prod := ![![1, 1], ![2, 0], ![0, 2], ![1, 1]] }
      (HasReactionDetailedBalance N k ![1, 0, 3, 2] → k 0 / k 1 = k 2 / k 3) ∧
      HasChainDetailedBalance (massAction N k fun r => (hk r).le))

end WantedExt.Biology.StochasticReactionBalance
