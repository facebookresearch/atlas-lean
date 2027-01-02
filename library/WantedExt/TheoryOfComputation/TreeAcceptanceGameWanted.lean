/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.TreeAcceptanceGame

/-!
# Acceptance of a tree as a game

This module states that a Muller tree automaton accepts a tree exactly when Automaton has a
winning strategy from the initial position of the acceptance game. The game, and the Muller tree
automata of Büchi, Rabin, Streett and parity tree automata, are defined in
`CSLibExt.Logics.TreeAcceptanceGame`.
-/

public section

namespace Cslib.Logic.TreeAutomata

/-- **Acceptance of a tree as a game, for Muller tree automata.** The repository page [Acceptance
of a tree as a
game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md)
states that a top-down tree automaton $\mathcal{A}$ accepts an infinite binary tree $t$ if and
only if Automaton has a winning strategy from the initial position
$(\varepsilon, t(\varepsilon), q_0)$ of the game $\Gamma_{\mathcal{A}, t}$, in which Automaton
chooses transitions of $\mathcal{A}$ and Pathfinder chooses directions; Automaton wins an infinite
play when the sequence of states it builds satisfies the acceptance condition of $\mathcal{A}$,
and loses a play that reaches a position where $\mathcal{A}$ has no transition. The page notes
that this does not require the parity condition in particular. It is stated here for Muller tree
automata: a Büchi, Rabin, Streett or parity tree automaton accepts the same trees as its Muller
presentation, which has the same initial state and transitions.

Source: as stated on the repository page [Acceptance of a tree as a
game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md),
which credits W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May
1996 (Section 6.2 and Remark 6.7) (not read; unverified). -/
public theorem_wanted MullerTreeAutomaton.mem_language_iff_mem_winningRegion {Q A : Type*}
    [Finite Q] [Finite A] (M : MullerTreeAutomaton Q A) (t : Tree A) :
    t ∈ M.language ↔
      acceptanceStart M.trans t M.initial ∈
        Cslib.Games.Arena.winningRegion (acceptanceWinning M.trans t M.accept) .even

end Cslib.Logic.TreeAutomata
