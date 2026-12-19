/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
public import Domains.Biology.Ecology.MemoryOnePartnerStrategies
import Mathlib.Tactic.NormNum

/-!
# Tit-for-tat in the discounted prisoner's dilemma

We use the behavioural strategies and discounted outcome distribution of the iterated game.
Multiplying the expected discounted payoff by a common positive constant does not change its
ordering: the normalized weights here are $(1-\beta)\beta^t$ with $t$ starting at zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.4, pp. 129–130, equation (6.2) uses unnormalized weights
starting at round one; Lemma 6.4.3 states the mutual Tit-for-Tat equilibrium. The normalized
zero-based payoff formulation is used here.
-/

public section

namespace Domains.Economics.TitForTatEquilibrium

open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma (tft)
open Domains.Biology.Ecology.MemoryOnePartnerStrategies
open MathlibExt.GameTheory.EvolutionaryGame
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted (payoffX)

local instance : Nonempty Strategy := ⟨tft⟩

/-- **Tit-for-tat is a Nash equilibrium in the discounted prisoner's dilemma.** Both players
cooperate in the first round and thereafter copy the opponent's most recent action. Mutual
cooperation pays each player $6$; a lone defector receives $8$ and the cooperator $0$; mutual
defection pays each player $2$. If the continuation probability satisfies $1/3<\beta<1$, neither
player can improve their expected discounted payoff by any unilateral behavioural strategy,
including one depending on the entire public history.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.4, pp. 129–130, equation (6.2), Definitions 6.4.1–6.4.2
and Lemma 6.4.3. The book defines behavioral strategies on action histories and states the
equilibrium for this payoff matrix when the discount factor exceeds one third and is below one.
The normalized discounted distribution, with round indices starting at zero, is the formulation
proved here. -/
theorem titForTat_isNash {β : ℝ} (hβ : 1 / 3 < β) (h₁ : β < 1) :
    (symmetricGame (fun σ τ : Strategy => discountedDist σ τ β ⬝ᵥ payoffX 6 0 8 2)).IsNash
      (fun _ => tft) := by
  have h₀ : 0 ≤ β := by linarith
  have partner : IsPartner 6 0 8 2 β tft :=
    (isPartner_titForTat_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₀ h₁).2
      ⟨by norm_num; exact hβ, by norm_num; exact hβ⟩
  exact (symmetricGame_isNash_iff _ _).2
    (isNash_of_isPartner (by norm_num) (by norm_num) h₀ h₁ partner).2

end Domains.Economics.TitForTatEquilibrium
