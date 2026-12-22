/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.Parity

/-!
# History-dependent strategies in parity games

The winning objective is a predicate on infinite sequences of positions, independent of the
choice of strategy.
-/

public section

namespace Cslib.Games.ParityGame

/-- **Winning with a history-dependent strategy.** Let $G$ be a parity game, $p$ a player,
$v$ a starting position and $W$ a condition on infinite sequences of positions. A strategy
$\sigma$ assigns to each finite list of past positions a positional strategy for $p$ in $G$.
At step $i$ of a play $\pi$, the list consists of the first $i$ positions in order, excluding
$\pi_i$; at step zero it is empty. If $p$ owns $\pi_i$, the assigned positional strategy
chooses the successor of $\pi_i$. The strategy $\sigma$ wins from $v$ for $W$ if every play
from $v$ that follows these choices satisfies $W$. -/
abbrev WinsFromWithHistory {V : Type*} {G : ParityGame V} {p : Player}
    (σ : List V → G.PositionalStrategy p) (W : ωSequence V → Prop) (v : V) : Prop :=
  ∀ π, G.IsPlay π → π 0 = v →
    (∀ i, G.owner (π i) = p → π (i + 1) = (σ (π.take i)).next (π i)) → W π

end Cslib.Games.ParityGame
