/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentTerminalReward

/-!
# Symmetric game networks with partial observation

A game network with `n` players is played on `n` copies of a one-player deterministic arena: a
configuration gives the state of each player's copy, every player moves in its own copy, and the
copies evolve independently. Each player `i` cannot tell apart the configurations related by an
equivalence relation `obs i`, and has an objective, a set of plays of the product game that is
closed under that relation, position by position. Strategies are pure and depend on the sequence
of configurations seen so far; a strategy is realisable when it chooses the same action after any
two histories of the product game that its player cannot tell apart. A Nash equilibrium from a
configuration is a realisable profile under which no losing player can win by changing only its
own strategy to another realisable one.

A symmetric representation is a family of permutations `π i j` of the players that carries the
observation relation and the objective of player `i` to those of player `j`; a profile is
symmetric for it when, after every history, every player plays the strategy of every other player
up to these permutations. The constrained existence problem asks for a Nash equilibrium, or a
symmetric one, from a given configuration that makes the players of a set `L` lose and those of a
set `W` win.

## Main definitions

- `GameNetwork`, `GameNetwork.next`, `GameNetwork.Strategy`, `GameNetwork.IsHistory`,
  `GameNetwork.outcomeHistory`, `GameNetwork.outcome`, `GameNetwork.Wins`.
- `GameNetwork.HistEquiv`, `GameNetwork.IsRealisable`, `GameNetwork.IsRealisableProfile`,
  `GameNetwork.IsNashEquilibriumFrom`.
- `permute`, `permuteHistory`, `GameNetwork.IsSymmetricRepresentation`,
  `GameNetwork.IsSymmetricProfile`, `GameNetwork.IsSymmetricNashEquilibriumFrom`.
- `GameNetwork.ConstrainedExistence`, `GameNetwork.SymmetricConstrainedExistence`.

## Main results

- `GameNetwork.outcome_zero`, `GameNetwork.outcome_succ`, `GameNetwork.outcomeHistory_zero`,
  `GameNetwork.outcomeHistory_succ`, and one `_iff` or `_apply` lemma per other definition: the
  definitions unfolded, for use in other modules.

## References

* Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games with
  partial observation", Proceedings of the 2nd International Workshop on Strategic Reasoning
  (SR 2014), EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1, Definitions 1, 4 and 7
  and Problem 1 (pp. 50–53).
* Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric graph games
  with partial observation", Information and Computation 254 (2017), 238–258 (not read;
  unverified), read in the authors' copy dated July 6, 2016, Section 2.2, p. 9.
-/

public section

set_option autoImplicit false

namespace Cslib.GameTheory.SymmetricGameNetwork

open Cslib.GameTheory.ConcurrentTerminalReward

/-- **Game networks.** A game network with $n$ players, over a set $S$ of states and a set $A$ of
actions consists of a one-player deterministic arena, given by a nonempty set `allow s` of
actions available in each state $s$ and a transition table `tab : S → A → S`; for each player
$i$, an equivalence relation `obs i` on the configurations $S^n$, relating the configurations
that player $i$ cannot tell apart; and for each player $i$ an objective `objective i`, a set of
plays $\rho\colon\mathbb N\to S^n$, that contains with each play every play $\rho'$ such that
$\rho(m)$ and $\rho'(m)$ are related by `obs i` for every $m$. The source takes finite sets of
states and actions; the definition allows arbitrary types.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
Definition 1 and the paragraph after it (arenas, pp. 50–51) and Definition 4 (game networks,
p. 51). -/
structure GameNetwork (n : ℕ) (S A : Type*) where
  /-- The actions available in each state of the one-player arena. -/
  allow : S → Set A
  /-- Every state has an available action. -/
  allow_nonempty : ∀ s, (allow s).Nonempty
  /-- The transition table of the one-player arena. -/
  tab : S → A → S
  /-- The configurations that each player cannot tell apart. -/
  obs : Fin n → Setoid (Fin n → S)
  /-- The objective of each player, a set of plays of the product game. -/
  objective : Fin n → Set (ℕ → Fin n → S)
  /-- Each objective is closed under the observation relation of its player, position by
  position. -/
  objective_closed : ∀ (i : Fin n) (ρ ρ' : ℕ → Fin n → S), ρ ∈ objective i →
    (∀ m, (obs i).r (ρ m) (ρ' m)) → ρ' ∈ objective i

namespace GameNetwork

variable {n : ℕ} {S A : Type*}

/-- **One step of the product game.** For a configuration $t \in S^n$ and actions $a_i$ chosen by
the players, the next configuration has, in the copy of each player $i$, the state that the
transition table gives for the state $t_i$ and the action $a_i$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
Definition 4 (the product arena, p. 51). -/
def next (G : GameNetwork n S A) (t : Fin n → S) (a : Fin n → A) : Fin n → S :=
  fun i => G.tab (t i) (a i)

/-- **Strategies.** A strategy of player $i$ maps every nonempty finite sequence of configurations
to an action that is available to player $i$ in its own state at the last configuration of the
sequence. The source defines strategies on histories only; here a strategy also chooses an
available action after the other sequences, and realisability constrains only its values on
histories.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 1 (strategies, p. 51). -/
structure Strategy (G : GameNetwork n S A) (i : Fin n) where
  /-- The action chosen after each nonempty finite sequence of configurations. -/
  toFun : StateHistory (Fin n → S) → A
  /-- The chosen action is available to the player in its own state at the last configuration. -/
  mem_allow : ∀ h, toFun h ∈ G.allow ((h.val.getLast h.property) i)

/-- **Histories of the product game.** A nonempty finite sequence of configurations is a history
when each configuration after the first is reached from the one before it by one step of the
product game in which every player plays an action available to it in its own state.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 1 (histories, p. 51) and Definition 4 (the product arena,
p. 51). -/
def IsHistory (G : GameNetwork n S A) (h : StateHistory (Fin n → S)) : Prop :=
  h.val.IsChain fun c c' => ∃ a : Fin n → A, (∀ j, a j ∈ G.allow (c j)) ∧ G.next c a = c'

/-- **The histories of the outcome of a profile.** For a strategy profile $\sigma$ and a
configuration $t$, the history at time $0$ is the one-element sequence $t$, and the history at
time $k + 1$ extends the history $h$ at time $k$ by the configuration reached from the last
configuration of $h$ when each player $i$ plays the action its strategy chooses after $h$.

Source: derived here. -/
noncomputable def outcomeHistory (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i)
    (t : Fin n → S) : ℕ → StateHistory (Fin n → S)
  | 0 => ⟨[t], by simp⟩
  | k + 1 =>
    let h := G.outcomeHistory σ t k
    ⟨h.val ++ [G.next (h.val.getLast h.property) (fun i => (σ i).toFun h)], by simp⟩

/-- **The outcome of a profile from a configuration.** For a strategy profile $\sigma$ and a
configuration $t$, the outcome is the play whose configuration at each time $k$ is the last
configuration of the history of `outcomeHistory` at time $k$: it starts at $t$, and at each step
every player plays the action its strategy chooses after the configurations seen so far. The
source calls the plays from $t$ that follow $\sigma$ the outcomes of $\sigma$ from $t$; in a game
network the transition table is a function.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 1 (outcomes of a strategy profile from a state, p. 51). -/
noncomputable def outcome (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) (t : Fin n → S)
    (k : ℕ) : Fin n → S :=
  (G.outcomeHistory σ t k).val.getLast (G.outcomeHistory σ t k).property

/-- **Winning from a configuration.** A strategy profile $\sigma$ is winning for player $i$ from
a configuration $t$ when the outcome of $\sigma$ from $t$ belongs to the objective of player $i$;
otherwise it is losing for $i$ from $t$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 1 (winning from a state, p. 51). -/
def Wins (G : GameNetwork n S A) (i : Fin n) (σ : ∀ i, G.Strategy i) (t : Fin n → S) : Prop :=
  G.outcome σ t ∈ G.objective i

/-- **Indistinguishable sequences.** Two nonempty finite sequences of configurations are
indistinguishable for player $i$ when they have the same length and their configurations at each
position are related by the observation relation of player $i$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
Definition 4 (the relations extended to sequences, p. 51). -/
def HistEquiv (G : GameNetwork n S A) (i : Fin n) (h h' : StateHistory (Fin n → S)) : Prop :=
  List.Forall₂ (G.obs i).r h.val h'.val

/-- **Realisable strategies.** A strategy of player $i$ is realisable when it chooses the same
action after any two histories of the product game that are indistinguishable for player $i$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 4 (realisable strategies, p. 52). -/
def IsRealisable (G : GameNetwork n S A) {i : Fin n} (σ : G.Strategy i) : Prop :=
  ∀ h h', G.IsHistory h → G.IsHistory h' → G.HistEquiv i h h' → σ.toFun h = σ.toFun h'

/-- **Realisable profiles.** A strategy profile is realisable when the strategy of every player is
realisable.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 4 (p. 52). -/
def IsRealisableProfile (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) : Prop :=
  ∀ i, G.IsRealisable (σ i)

/-- **Nash equilibria from a configuration.** We call a strategy profile $\sigma$ a Nash
equilibrium from a configuration $t$ when it is realisable and every player $i$ for whom
$\sigma$ is losing from $t$ stays losing from $t$ when it replaces its own strategy by any
realisable strategy, the strategies of the other players being unchanged.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 1 (Nash equilibria, p. 51) and the paragraph after Definition 4
(strategies respect the observation, p. 52). -/
def IsNashEquilibriumFrom (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) (t : Fin n → S) :
    Prop :=
  G.IsRealisableProfile σ ∧ ∀ i, ¬ G.Wins i σ t → ∀ τ : G.Strategy i, G.IsRealisable τ →
    ¬ G.Wins i (Function.update σ i τ) t

end GameNetwork

/-- **Permuting a configuration.** For a permutation $\pi$ of the players and a configuration
$t = (s_k)_k$, the configuration $t(\pi)$ is $(s_{\pi(k)})_k$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph before Definition 7 (p. 52). -/
def permute {n : ℕ} {S : Type*} (π : Equiv.Perm (Fin n)) (t : Fin n → S) : Fin n → S :=
  fun k => t (π k)

/-- **Permuting a sequence of configurations.** For a permutation $\pi$ of the players, the
sequence obtained from a nonempty finite sequence $h$ of configurations by permuting each of its
configurations with $\pi$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph before Definition 7 (p. 52). -/
def permuteHistory {n : ℕ} {S : Type*} (π : Equiv.Perm (Fin n))
    (h : StateHistory (Fin n → S)) : StateHistory (Fin n → S) :=
  ⟨h.val.map (permute π), by simpa using h.property⟩

namespace GameNetwork

variable {n : ℕ} {S A : Type*}

/-- **Symmetric representations.** A family $(\pi_{i,j})_{i,j}$ of permutations of the players is
a symmetric representation of a game network when the following hold for every three players
$i$, $j$ and $k$: $\pi_{i,j}(i) = j$; $\pi_{i,i} = \mathrm{id}$;
$\pi_{i,j} = \pi_{k,j} \circ \pi_{i,k}$; two configurations $t$ and $t'$ are related by the
observation relation of player $i$ exactly when $t(\pi_{i,j}^{-1})$ and $t'(\pi_{i,j}^{-1})$ are
related by that of player $j$; and a play $\rho$ belongs to the objective of player $i$ exactly
when the play obtained by permuting each of its configurations with $\pi_{i,j}^{-1}$ belongs to
the objective of player $j$. A game network is symmetric when it has a symmetric representation.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
Definition 7 (p. 52). -/
def IsSymmetricRepresentation (G : GameNetwork n S A) (π : Fin n → Fin n → Equiv.Perm (Fin n)) :
    Prop :=
  ∀ i j k : Fin n, π i j i = j ∧ π i i = 1 ∧ π k j * π i k = π i j ∧
    (∀ t t' : Fin n → S,
      (G.obs i).r t t' ↔ (G.obs j).r (permute (π i j)⁻¹ t) (permute (π i j)⁻¹ t')) ∧
    ∀ ρ : ℕ → Fin n → S,
      ρ ∈ G.objective i ↔ (fun m => permute (π i j)⁻¹ (ρ m)) ∈ G.objective j

/-- **Symmetric profiles.** Given a family $(\pi_{i,j})_{i,j}$ of permutations of the players, we
call a strategy profile $\sigma$ symmetric when it is realisable and
$\sigma_i(h) = \sigma_j(h(\pi_{i,j}^{-1}))$ holds for every history $h$ of the product game and
any two players $i$, $j$, where $h(\pi_{i,j}^{-1})$ permutes each configuration of $h$ with
$\pi_{i,j}^{-1}$.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
the paragraph after Definition 7 (symmetric strategy profiles, p. 52). -/
def IsSymmetricProfile (G : GameNetwork n S A) (π : Fin n → Fin n → Equiv.Perm (Fin n))
    (σ : ∀ i, G.Strategy i) : Prop :=
  G.IsRealisableProfile σ ∧ ∀ (i j : Fin n) (h : StateHistory (Fin n → S)), G.IsHistory h →
    (σ i).toFun h = (σ j).toFun (permuteHistory (π i j)⁻¹ h)

/-- **Symmetric Nash equilibria.** For a family of permutations of the players, a symmetric Nash
equilibrium from a configuration $t$ is a Nash equilibrium from $t$ that is a symmetric profile.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric graph
games with partial observation", Information and Computation 254 (2017), 238–258 (not read;
unverified), read in the authors' copy dated July 6, 2016, Section 2.2, p. 9. -/
def IsSymmetricNashEquilibriumFrom (G : GameNetwork n S A)
    (π : Fin n → Fin n → Equiv.Perm (Fin n)) (σ : ∀ i, G.Strategy i) (t : Fin n → S) : Prop :=
  G.IsNashEquilibriumFrom σ t ∧ G.IsSymmetricProfile π σ

/-- **The constrained existence problem.** Given a configuration $t$ and sets $L$ and $W$ of
players, this problem is to decide if a Nash equilibrium from $t$ exists that is losing from $t$
for every player of $L$ and winning from $t$ for every player of $W$. With $L$ and $W$ empty it
is the existence problem, and with $W$ the set of all players the positive existence problem.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
Problem 1 and the sentence after it (p. 53). -/
def ConstrainedExistence (G : GameNetwork n S A) (t : Fin n → S) (L W : Set (Fin n)) : Prop :=
  ∃ σ : ∀ i, G.Strategy i, G.IsNashEquilibriumFrom σ t ∧ (∀ i ∈ L, ¬ G.Wins i σ t) ∧
    ∀ i ∈ W, G.Wins i σ t

/-- **The constrained existence problem for symmetric Nash equilibria.** For a family of
permutations of the players, a configuration $t$ and sets $L$ and $W$ of players, this problem
is to decide if there exists, from $t$, a symmetric Nash equilibrium that is losing from $t$
for every player of $L$ and winning from $t$ for every player of $W$. In the source the inputs
are a symmetric game network together with a symmetric representation of it; the definition
takes any network and any family of permutations.

Source: Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games
with partial observation", SR 2014, EPTCS 146 (2014), 49–55, arXiv:1404.0839v1, Section 2.1,
Problem 1 and the sentence after it (p. 53). -/
def SymmetricConstrainedExistence (G : GameNetwork n S A)
    (π : Fin n → Fin n → Equiv.Perm (Fin n)) (t : Fin n → S) (L W : Set (Fin n)) : Prop :=
  ∃ σ : ∀ i, G.Strategy i, G.IsSymmetricNashEquilibriumFrom π σ t ∧
    (∀ i ∈ L, ¬ G.Wins i σ t) ∧ ∀ i ∈ W, G.Wins i σ t

/-! ### Unfolding lemmas -/

/-- **One step of the product game, unfolded.** The state of player $i$ in the configuration
reached from $t$ by the actions $a$ is the state the transition table gives for $t_i$ and $a_i$.

Source: derived here. -/
theorem next_apply (G : GameNetwork n S A) (t : Fin n → S) (a : Fin n → A) (i : Fin n) :
    G.next t a i = G.tab (t i) (a i) := by
  simp only [next]

/-- **The outcome history at time zero.** The history of the outcome of a profile from $t$ at
time $0$ is the one-element sequence $t$.

Source: derived here. -/
theorem outcomeHistory_zero (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) (t : Fin n → S) :
    (G.outcomeHistory σ t 0).val = [t] := by
  simp [outcomeHistory]

/-- **The outcome at time zero.** The outcome of a profile from a configuration $t$ starts at
$t$.

Source: derived here. -/
theorem outcome_zero (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) (t : Fin n → S) :
    G.outcome σ t 0 = t := by
  simp [outcome, outcomeHistory]

/-- **The outcome one step later.** The configuration of the outcome of a profile $\sigma$ from
$t$ at time $k + 1$ is reached from its configuration at time $k$ when every player $i$ plays
the action $\sigma_i$ chooses after the outcome history at time $k$.

Source: derived here. -/
theorem outcome_succ (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) (t : Fin n → S) (k : ℕ) :
    G.outcome σ t (k + 1) =
      G.next (G.outcome σ t k) (fun i => (σ i).toFun (G.outcomeHistory σ t k)) := by
  simp [outcome, outcomeHistory]

/-- **The outcome history one step later.** The outcome history at time $k + 1$ extends the one
at time $k$ by the configuration of the outcome at time $k + 1$.

Source: derived here. -/
theorem outcomeHistory_succ (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) (t : Fin n → S)
    (k : ℕ) :
    (G.outcomeHistory σ t (k + 1)).val =
      (G.outcomeHistory σ t k).val ++ [G.outcome σ t (k + 1)] := by
  rw [outcome_succ]
  simp [outcome, outcomeHistory]

/-- **Unfolding winning.** A profile $\sigma$ is winning for player $i$ from $t$ exactly when the
outcome of $\sigma$ from $t$ belongs to the objective of player $i$.

Source: derived here. -/
theorem wins_iff (G : GameNetwork n S A) (i : Fin n) (σ : ∀ i, G.Strategy i) (t : Fin n → S) :
    G.Wins i σ t ↔ G.outcome σ t ∈ G.objective i :=
  Iff.rfl

/-- **Unfolding indistinguishability.** Two sequences are indistinguishable for player $i$ exactly
when the observation relation of player $i$ relates them position by position.

Source: derived here. -/
theorem histEquiv_iff (G : GameNetwork n S A) (i : Fin n) (h h' : StateHistory (Fin n → S)) :
    G.HistEquiv i h h' ↔ List.Forall₂ (G.obs i).r h.val h'.val :=
  Iff.rfl

/-- **Unfolding histories.** A sequence is a history exactly when each pair of consecutive
configurations is linked by one step of the product game with available actions.

Source: derived here. -/
theorem isHistory_iff (G : GameNetwork n S A) (h : StateHistory (Fin n → S)) :
    G.IsHistory h ↔
      h.val.IsChain fun c c' => ∃ a : Fin n → A, (∀ j, a j ∈ G.allow (c j)) ∧ G.next c a = c' :=
  Iff.rfl

/-- **Unfolding realisability.** A strategy of player $i$ is realisable exactly when it chooses
the same action after any two histories that are indistinguishable for player $i$.

Source: derived here. -/
theorem isRealisable_iff (G : GameNetwork n S A) {i : Fin n} (σ : G.Strategy i) :
    G.IsRealisable σ ↔
      ∀ h h', G.IsHistory h → G.IsHistory h' → G.HistEquiv i h h' → σ.toFun h = σ.toFun h' :=
  Iff.rfl

/-- **Unfolding realisable profiles.** A profile is realisable exactly when every strategy in it
is realisable.

Source: derived here. -/
theorem isRealisableProfile_iff (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i) :
    G.IsRealisableProfile σ ↔ ∀ i, G.IsRealisable (σ i) :=
  Iff.rfl

/-- **Unfolding Nash equilibria.** A profile is a Nash equilibrium from $t$ exactly when it is
realisable and no player losing from $t$ wins from $t$ after replacing its own strategy by a
realisable one.

Source: derived here. -/
theorem isNashEquilibriumFrom_iff (G : GameNetwork n S A) (σ : ∀ i, G.Strategy i)
    (t : Fin n → S) :
    G.IsNashEquilibriumFrom σ t ↔
      G.IsRealisableProfile σ ∧ ∀ i, ¬ G.Wins i σ t → ∀ τ : G.Strategy i, G.IsRealisable τ →
        ¬ G.Wins i (Function.update σ i τ) t :=
  Iff.rfl

/-- **Unfolding symmetric representations.** The five conditions of a symmetric representation,
for every three players.

Source: derived here. -/
theorem isSymmetricRepresentation_iff (G : GameNetwork n S A)
    (π : Fin n → Fin n → Equiv.Perm (Fin n)) :
    G.IsSymmetricRepresentation π ↔
      ∀ i j k : Fin n, π i j i = j ∧ π i i = 1 ∧ π k j * π i k = π i j ∧
        (∀ t t' : Fin n → S,
          (G.obs i).r t t' ↔ (G.obs j).r (permute (π i j)⁻¹ t) (permute (π i j)⁻¹ t')) ∧
        ∀ ρ : ℕ → Fin n → S,
          ρ ∈ G.objective i ↔ (fun m => permute (π i j)⁻¹ (ρ m)) ∈ G.objective j :=
  Iff.rfl

/-- **Unfolding symmetric profiles.** A profile is symmetric for a family of permutations exactly
when it is realisable and satisfies the symmetry equation after every history.

Source: derived here. -/
theorem isSymmetricProfile_iff (G : GameNetwork n S A) (π : Fin n → Fin n → Equiv.Perm (Fin n))
    (σ : ∀ i, G.Strategy i) :
    G.IsSymmetricProfile π σ ↔
      G.IsRealisableProfile σ ∧ ∀ (i j : Fin n) (h : StateHistory (Fin n → S)), G.IsHistory h →
        (σ i).toFun h = (σ j).toFun (permuteHistory (π i j)⁻¹ h) :=
  Iff.rfl

/-- **Unfolding symmetric Nash equilibria.** A profile is, from $t$, a symmetric Nash
equilibrium exactly when it is a symmetric profile and, from $t$, a Nash equilibrium.

Source: derived here. -/
theorem isSymmetricNashEquilibriumFrom_iff (G : GameNetwork n S A)
    (π : Fin n → Fin n → Equiv.Perm (Fin n)) (σ : ∀ i, G.Strategy i) (t : Fin n → S) :
    G.IsSymmetricNashEquilibriumFrom π σ t ↔
      G.IsNashEquilibriumFrom σ t ∧ G.IsSymmetricProfile π σ :=
  Iff.rfl

/-- **Unfolding constrained existence.** The constrained existence problem from $t$ for $L$ and
$W$ has a positive answer exactly when some Nash equilibrium from $t$ is losing for every player
of $L$ and winning for every player of $W$.

Source: derived here. -/
theorem constrainedExistence_iff (G : GameNetwork n S A) (t : Fin n → S) (L W : Set (Fin n)) :
    G.ConstrainedExistence t L W ↔
      ∃ σ : ∀ i, G.Strategy i, G.IsNashEquilibriumFrom σ t ∧ (∀ i ∈ L, ¬ G.Wins i σ t) ∧
        ∀ i ∈ W, G.Wins i σ t :=
  Iff.rfl

/-- **Unfolding symmetric constrained existence.** The symmetric problem has a positive answer
exactly when there is, from $t$, a symmetric Nash equilibrium that is losing for every player of
$L$ and winning for every player of $W$.

Source: derived here. -/
theorem symmetricConstrainedExistence_iff (G : GameNetwork n S A)
    (π : Fin n → Fin n → Equiv.Perm (Fin n)) (t : Fin n → S) (L W : Set (Fin n)) :
    G.SymmetricConstrainedExistence π t L W ↔
      ∃ σ : ∀ i, G.Strategy i, G.IsSymmetricNashEquilibriumFrom π σ t ∧
        (∀ i ∈ L, ¬ G.Wins i σ t) ∧ ∀ i ∈ W, G.Wins i σ t :=
  Iff.rfl

end GameNetwork

/-- **Unfolding the permutation of a configuration.** The state of player $k$ in $t(\pi)$ is the
state of player $\pi(k)$ in $t$.

Source: derived here. -/
theorem permute_apply {n : ℕ} {S : Type*} (π : Equiv.Perm (Fin n)) (t : Fin n → S) (k : Fin n) :
    permute π t k = t (π k) := by
  simp only [permute]

/-- **Unfolding the permutation of a sequence.** Permuting a sequence of configurations permutes
each of its configurations.

Source: derived here. -/
theorem permuteHistory_val {n : ℕ} {S : Type*} (π : Equiv.Perm (Fin n))
    (h : StateHistory (Fin n → S)) : (permuteHistory π h).val = h.val.map (permute π) := by
  simp only [permuteHistory]

end Cslib.GameTheory.SymmetricGameNetwork
