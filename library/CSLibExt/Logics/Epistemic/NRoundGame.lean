/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Basic

/-!
# The n-round game between two pointed epistemic models

The game $\mathcal G_n((M, w), (N, v))$ compares a world $w$ of an epistemic model $M$ with a world
$v$ of an epistemic model $N$, over the same atoms and agents, for $n$ rounds. In each round player
I moves in one of the models, along the accessibility relation of an agent or along a finite chain
of steps by members of a set of agents, and player II answers in the other model in the same way.
Player II wins a play when II answers every move and the two worlds agree on every atom at every
stage.

## Main definitions

* `Cslib.Epistemic.NRoundGame.IIWins`: player II has a winning strategy in the game.

## Implementation notes

`IIWins` is defined by the recursion on $n$ by which the page defines the game; strategies are not
represented as objects.
-/

@[expose] public section

namespace Cslib.Epistemic.NRoundGame

variable {W V Atom Agent : Type*}

/-- **The n-round game between two pointed epistemic models.** Let $M$ and $N$ be epistemic models
over the same atoms and the same agents, with accessibility relations $R^M_i$ and $R^N_i$ for each
agent $i$. For a set $G$ of agents, a world $w'$ of $M$ is $G$-reachable from a world $w$ when some
finite chain of steps $u \mathrel{R^M_i} u'$ with $i \in G$, the chain with no steps included,
leads from $w$ to $w'$ (`Relation.ReflTransGen (groupRel M G) w w'`); likewise in $N$. For a world
$w$ of $M$, a world $v$ of $N$ and a natural number $n$, the game $\mathcal G_n((M, w), (N, v))$
between two players, I and II, is defined by recursion on $n$.

* In $\mathcal G_0((M, w), (N, v))$, II wins if $w$ and $v$ satisfy the same atoms, and I wins
  otherwise.
* In $\mathcal G_{n+1}((M, w), (N, v))$, I wins at once if $w$ and $v$ differ on some atom.
  Otherwise I makes a knowledge move, choosing one of the two models and an agent $i$, or a
  common-knowledge move, choosing one of the two models and a set $G$ of agents. If I chooses $M$,
  I picks a world $w'$ with $w \mathrel{R^M_i} w'$, or $G$-reachable from $w$, and II replies with
  a world $v'$ with $v \mathrel{R^N_i} v'$, or $G$-reachable from $v$; if I chooses $N$, I picks
  such a world $v'$ in $N$ and II replies with such a world $w'$ in $M$. As the page assumes, II
  loses if II has no reply, and otherwise, after either kind of move, the players play
  $\mathcal G_n((M, w'), (N, v'))$.

`IIWins M N n w v` holds when II has a winning strategy in $\mathcal G_n((M, w), (N, v))$, written
$(M, w) \sim_n (N, v)$.

That II loses a play in which II has no reply, and that play continues after a common-knowledge
move as after a knowledge move, are the page's assumptions.

Source: the reachability relation and the games are in [A. Baltag, L. S. Moss and S. Solecki,
*Logics for Epistemic Actions: Completeness, Decidability, Expressivity* (as revised on 27 June
2023: Section 2.1, pp. 100–101, the reachability relation; Section 6.2.1, pp. 139–140, the games)
(not read; unverified)][baltag2023logics]. -/
def IIWins (M : Model W Atom Agent) (N : Model V Atom Agent) : Nat → W → V → Prop
  | 0, w, v => ∀ p, M.valuation w p ↔ N.valuation v p
  | n + 1, w, v => (∀ p, M.valuation w p ↔ N.valuation v p) ∧
      (∀ i, (∀ w', M.rel i w w' → ∃ v', N.rel i v v' ∧ IIWins M N n w' v') ∧
        ∀ v', N.rel i v v' → ∃ w', M.rel i w w' ∧ IIWins M N n w' v') ∧
      ∀ G : Set Agent,
        (∀ w', Relation.ReflTransGen (groupRel M G) w w' →
          ∃ v', Relation.ReflTransGen (groupRel N G) v v' ∧ IIWins M N n w' v') ∧
        ∀ v', Relation.ReflTransGen (groupRel N G) v v' →
          ∃ w', Relation.ReflTransGen (groupRel M G) w w' ∧ IIWins M N n w' v'

end Cslib.Epistemic.NRoundGame
