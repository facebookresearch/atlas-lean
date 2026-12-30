/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.Parity

/-!
# Positional determinacy of parity games on arbitrary arenas
-/

namespace Cslib.Games.ParityGame

/-- **Positional determinacy on arbitrary arenas.** Let $G$ be a parity game whose natural-number
priorities take only finitely many values. The set of positions may be infinite, and every
position has a legal move. The largest priority seen infinitely often decides the play: Eve wins
if it is even and Adam wins if it is odd. From each starting position, one player has a positional
strategy that wins every play from that position consistent with the strategy. The strategy
chooses a legal move based only on the current position whenever that player moves.

Source: [W. Thomas, *Languages, Automata, and Logic* (Bericht 9607, Definition 6.4 and
Theorem 6.13, Rabin chain formulation)][thomas1996languages] (not read; unverified). -/
public theorem_wanted exists_winsFrom_of_finite_priorities {Pos : Type*} (G : ParityGame Pos) :
    (Set.range G.priority).Finite →
      ∀ v : Pos, ∃ (p : Player) (σ : G.PositionalStrategy p), WinsFrom σ v

end Cslib.Games.ParityGame
