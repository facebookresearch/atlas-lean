/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.UtilityGame
public import MathlibExt.GameTheory.PotentialGame
import MathlibExt.GameTheory.PotentialGameNormalForm
import Mathlib.Tactic

/-!
# Finite basic utility games are exact potential games

In a utility game each of finitely many players chooses an element from its finite nonempty action
set, the social value $V$ is a function of the set of chosen elements, and players maximize their
payoffs. In a basic utility game (`UtilityGame.IsBasic`) each player is paid exactly its marginal
contribution $V(X) - V(X_{-i})$, where $X$ is the set of all chosen elements and $X_{-i}$ the set
chosen by the other players. Does selfish play then lead to a good outcome?

For a basic utility game:

* `IsBasic.isExactPotential`: a unilateral move changes the mover's payoff by exactly the change
  in $V$, so $-V$ is an exact potential for the costs $-u_i$ (`IsExactPotential`).
* `IsBasic.wellFounded_improvingMove`: every sequence of unilateral moves that strictly raise
  the mover's payoff is finite (the finite improvement property).
* `IsBasic.isNash_of_forall_le`: every profile of greatest social value is a pure Nash
  equilibrium.
* `IsBasic.exists_isNash_forall_le`: some pure Nash equilibrium has the greatest social value of
  all profiles; the price of stability is $1$.

Only the equality of payoffs and marginal contributions is used: neither diminishing returns nor
the bound on total payoffs is needed.

**Reading.** If two players each choose one of two sites and $V$ counts the distinct sites
chosen, then each is paid $1$ for a site of its own and $0$ for a shared one; choosing different
sites is a pure Nash equilibrium of value $2$, the greatest value.
-/

@[expose] public section

namespace Cslib.GameTheory.UtilityGame

open MathlibExt.GameTheory MathlibExt.GameTheory.PotentialGame

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A] {G : UtilityGame ι A}

/-- **For a basic utility game, a unilateral move of a player changes its payoff by exactly the
change in social value: minus the social value is an exact potential for the costs, minus the
payoffs.** Here a player's payoff is its marginal contribution, and the elements chosen by the other
players do not change when the player moves.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007), and A. Vetta, Nash equilibria
in competitive societies, with applications to facility location, traffic routing and auctions, FOCS
(2002). -/
theorem IsBasic.isExactPotential (hG : G.IsBasic) :
    IsExactPotential (fun i (s : G.Profile) => -G.toStrategicGame.payoff i s)
      (fun s => -G.profileValue s) := by
  intro s i a
  simp only [hG.payoff_eq_marginal, marginalValue, chosenWithout_update]
  ring

/-- **For a basic utility game, every sequence of unilateral moves, each of which strictly raises
the payoff of the player who moves, is finite.** Precisely, the relation of strictly improving moves
for the costs, minus the payoffs, is well founded.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007), and A. Vetta, Nash equilibria
in competitive societies, with applications to facility location, traffic routing and auctions, FOCS
(2002). -/
theorem IsBasic.wellFounded_improvingMove (hG : G.IsBasic) :
    WellFounded (ImprovingMove fun i (s : G.Profile) => -G.toStrategicGame.payoff i s) :=
  hG.isExactPotential.wellFounded_improvingMove

/-- **For a basic utility game, every profile of greatest social value is a pure Nash equilibrium.**

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007), and A. Vetta, Nash equilibria
in competitive societies, with applications to facility location, traffic routing and auctions, FOCS
(2002). -/
theorem IsBasic.isNash_of_forall_le (hG : G.IsBasic) {s : G.Profile}
    (hs : ∀ t, G.profileValue t ≤ G.profileValue s) : G.toStrategicGame.IsNash s := by
  exact (PotentialGame.isPureNash_cost_iff_isNash _ s).1
    (hG.isExactPotential.isPureNash_of_forall_le fun t => neg_le_neg (hs t))

/-- **For a basic utility game, some pure Nash equilibrium has the greatest social value of all
profiles.** The action sets are finite and nonempty, so a profile of greatest social value exists.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007), and A. Vetta, Nash equilibria
in competitive societies, with applications to facility location, traffic routing and auctions, FOCS
(2002). -/
theorem IsBasic.exists_isNash_forall_le (hG : G.IsBasic) :
    ∃ s : G.Profile, G.toStrategicGame.IsNash s ∧ ∀ t, G.profileValue t ≤ G.profileValue s := by
  have : Nonempty G.Profile := ⟨fun i => (G.toStrategicGame.strategy_nonempty i).some⟩
  obtain ⟨s, hs⟩ := Finite.exists_max G.profileValue
  exact ⟨s, hG.isNash_of_forall_le hs, hs⟩

end Cslib.GameTheory.UtilityGame
