/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.ArenaMemory
public import CSLibExt.Logics.TreeAutomata

/-!
# Acceptance of a tree as a game

* `Cslib.Logic.TreeAutomata.acceptanceArena`: the game between Automaton and Pathfinder of a
  top-down tree automaton on an infinite binary tree, completed by a rejecting sink.
* `Cslib.Logic.TreeAutomata.acceptanceStart`: its initial position.
* `Cslib.Logic.TreeAutomata.acceptanceWinning`: the plays Automaton wins for a Muller condition.
* `Cslib.Logic.TreeAutomata.acceptanceStart_not_mem_winningRegion`: Automaton has no winning
  strategy from an initial position without a transition.
* `toMuller` and `language_toMuller`: the Büchi, Rabin, Streett and parity tree automata as
  Muller tree automata with the same initial state and transitions, and with the same accepted
  trees (`language_toMuller`).
-/

public section

namespace Cslib.Logic.TreeAutomata

open Cslib.Logic.S2S Cslib.Games

variable {Q A : Type*}

-- Positions: Automaton moves at `automaton w q`, the position `(w, t(w), q)`; Pathfinder moves at
-- `pathfinder w τ`, after Automaton chose the transition `τ` at the node `w`; `sink` is the
-- rejecting sink.
private inductive Position (Q A : Type*) where
  | automaton (w : Node) (q : Q)
  | pathfinder (w : Node) (τ : Q × A × Q × Q)
  | sink

-- Moves: Automaton's choice of a transition, Pathfinder's choice of a child, the move into the
-- sink from a position without a transition, and the move that stays in the sink.
private inductive Move (Q A : Type*) where
  | choose (w : Node) (τ : Q × A × Q × Q)
  | left (w : Node) (τ : Q × A × Q × Q)
  | right (w : Node) (τ : Q × A × Q × Q)
  | stuck (w : Node) (q : Q)
  | idle

namespace Move

private def source : Move Q A → Position Q A
  | choose w τ => .automaton w τ.1
  | left w τ => .pathfinder w τ
  | right w τ => .pathfinder w τ
  | stuck w q => .automaton w q
  | idle => .sink

private def target : Move Q A → Position Q A
  | choose w τ => .pathfinder w τ
  | left w τ => .automaton (w ++ [false]) τ.2.2.1
  | right w τ => .automaton (w ++ [true]) τ.2.2.2
  | stuck _ _ => .sink
  | idle => .sink

-- Automaton chooses a transition of `trans` that reads the letter of the node, and enters the
-- sink only from a position at which `trans` has no such transition.
private def IsLegal (trans : Set (Q × A × Q × Q)) (t : Tree A) : Move Q A → Prop
  | choose w τ => τ ∈ trans ∧ τ.2.1 = t w
  | stuck w q => ∀ τ ∈ trans, τ.1 = q → τ.2.1 ≠ t w
  | _ => True

-- The state at which Automaton chose the transition of the round, and `none` in the sink.
private def color : Move Q A → Option Q
  | choose _ τ => some τ.1
  | left _ τ => some τ.1
  | right _ τ => some τ.1
  | stuck _ _ => none
  | idle => none

end Move

/-- **The acceptance game of a tree.** For the transition relation
$\Delta \subseteq Q \times A \times Q \times Q$ of a top-down tree automaton and a tree $t$,
Automaton, the even player, and Pathfinder, the odd player, play from the positions $(w, t(w), q)$:
Automaton chooses a transition $(q, t(w), q', q'')$ in $\Delta$, and Pathfinder chooses a
direction, moving to $(w0, t(w0), q')$ or $(w1, t(w1), q'')$.

Pathfinder moves at positions $(w, t(w), \tau)$ of its own, reached after Automaton chooses the
transition $\tau$. The rejecting sink position is introduced here: a position at which $\Delta$
has no transition leads to a sink position that belongs to Pathfinder and has a single move, so
that every play is infinite.

Source: as defined on the repository page [Acceptance of a tree as a
game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md),
which credits W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May
1996 (Section 6.2 and Remark 6.7) (not read; unverified); Pathfinder's positions
$(w, t(w), \tau)$ follow W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität
Kiel, May 1996 (Section 6.2, p. 48) (not read; unverified). -/
def acceptanceArena (trans : Set (Q × A × Q × Q)) (t : Tree A) : Arena where
  Vertex := Position Q A
  Edge := {e : Move Q A // e.IsLegal trans t}
  source e := e.1.source
  target e := e.1.target
  total x := by
    cases x with
    | automaton w q =>
      by_cases h : ∃ τ ∈ trans, τ.1 = q ∧ τ.2.1 = t w
      · obtain ⟨τ, hτ, rfl, hτt⟩ := h
        exact ⟨⟨.choose w τ, hτ, hτt⟩, rfl⟩
      · exact ⟨⟨.stuck w q, fun τ hτ hq hτt => h ⟨τ, hτ, hq, hτt⟩⟩, rfl⟩
    | pathfinder w τ => exact ⟨⟨.left w τ, trivial⟩, rfl⟩
    | sink => exact ⟨⟨.idle, trivial⟩, rfl⟩
  -- Automaton is `Player.even`, and Pathfinder `Player.odd`.
  owner
    | .automaton _ _ => .even
    | _ => .odd

/-- **The initial position of the acceptance game.** The position
$(\varepsilon, t(\varepsilon), q_0)$ at the root in the state $q_0$, at which Automaton moves.

Source: as defined on the repository page [Acceptance of a tree as a
game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md),
which credits W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May
1996 (Section 6.2 and Remark 6.7) (not read; unverified). -/
noncomputable def acceptanceStart (trans : Set (Q × A × Q × Q)) (t : Tree A) (q₀ : Q) :
    (acceptanceArena trans t).Vertex :=
  Position.automaton [] q₀

/-- **Automaton's winning plays.** For a family $\mathcal{F}$ of sets of states, Automaton wins an
infinite play of the acceptance game when the set of states at which Automaton chooses a
transition infinitely often belongs to $\mathcal{F}$, as in the Muller condition, and loses a play
that reaches a position without a transition.

This encoding of the winning condition is introduced here: such a play enters the sink, and
Automaton wins only the plays that never enter the sink.

Source: as defined on the repository page [Acceptance of a tree as a
game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md),
which credits W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May
1996 (Section 6.2 and Remark 6.7) (not read; unverified). -/
noncomputable def acceptanceWinning (trans : Set (Q × A × Q × Q)) (t : Tree A)
    (accept : Set (Set Q)) : Set (acceptanceArena trans t).Play :=
  Arena.condition (A := acceptanceArena trans t) (fun e => Move.color e.1)
    {s | (∀ n, s n ≠ none) ∧ {q | some q ∈ s.infOcc} ∈ accept}

/-- **A position without a transition is lost.** If no transition in $\Delta$ leaves the state
$q_0$ on the letter $t(\varepsilon)$ of the root, then Automaton has no winning strategy in the
acceptance game from the initial position $(\varepsilon, t(\varepsilon), q_0)$, whatever the
family $\mathcal{F}$ of sets of states.

Source: derived here from the repository page [Acceptance of a tree as a
game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md). -/
theorem acceptanceStart_not_mem_winningRegion {trans : Set (Q × A × Q × Q)} {t : Tree A}
    {q₀ : Q} (h : ∀ τ ∈ trans, τ.1 = q₀ → τ.2.1 ≠ t []) (accept : Set (Set Q)) :
    acceptanceStart trans t q₀ ∉
      Arena.winningRegion (acceptanceWinning trans t accept) .even := by
  rintro ⟨σ, hσ⟩
  -- the play that enters the sink at once and stays there
  let π : (acceptanceArena trans t).Play :=
    { start := acceptanceStart trans t q₀
      edges := ⟨fun n => match n with
        | 0 => ⟨.stuck [] q₀, h⟩
        | _ + 1 => ⟨.idle, trivial⟩⟩
      first_edge := rfl
      adjacent := fun n => by cases n <;> rfl }
  have hcons : Arena.Consistent σ π := by
    intro n owns
    cases n with
    | zero =>
      -- the only move at the initial position is the move into the sink
      generalize σ (π.prefix 0) owns = mv
      obtain ⟨⟨m, hm⟩, hsrc⟩ := mv
      change Move.source m = Position.automaton [] q₀ at hsrc
      cases m with
      | choose w τ =>
        cases hsrc
        exact absurd hm.2 (h τ hm.1 rfl)
      | left w τ => cases hsrc
      | right w τ => cases hsrc
      | stuck w q =>
        cases hsrc
        rfl
      | idle => cases hsrc
    | succ n =>
      change (acceptanceArena trans t).owner ((acceptanceArena trans t).target (π.edges n)) =
        .even at owns
      cases n <;> cases owns
  exact (hσ π rfl hcons).1 0 rfl

namespace MullerTreeAutomaton

variable [Finite Q] [Finite A]

/-- **Successful runs of a Muller tree automaton, unfolded.** A run $\rho$ of a Muller tree
automaton $M$ is successful exactly when, on every path $\pi$ of the binary tree, the set of
states occurring infinitely often along $\pi$ belongs to the accepting family of $M$.

Source: derived here. -/
theorem isSuccessful_iff (M : MullerTreeAutomaton Q A) (ρ : Node → Q) :
    M.IsSuccessful ρ ↔ ∀ π, infOnPath ρ π ∈ M.accept :=
  Iff.rfl

end MullerTreeAutomaton

namespace BuchiTreeAutomaton

variable [Finite Q] [Finite A]

/-- **Muller presentation of a Büchi tree automaton.** The Muller tree automaton with the
initial state and the transitions of a Büchi tree automaton $B$ whose accepting family consists of
the sets of states that meet the accepting set $F$ of $B$.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May 1996
(proof of Proposition 5.3, p. 29, and p. 44, after Definition 6.1) (not read; unverified). -/
def toMuller (B : BuchiTreeAutomaton Q A) : MullerTreeAutomaton Q A where
  initial := B.initial
  trans := B.trans
  accept := {X | (X ∩ B.accept).Nonempty}

/-- **Successful runs of a Büchi tree automaton via its Muller presentation.** A run $\rho$ of
a Büchi tree automaton $B$ is successful exactly when, on every path $\pi$ of the binary tree, the
set of states occurring infinitely often along $\pi$ belongs to the accepting family of the Muller
presentation of $B$, that is, meets the accepting set $F$ of $B$.

Source: derived here. -/
theorem isSuccessful_iff (B : BuchiTreeAutomaton Q A) (ρ : Node → Q) :
    B.IsSuccessful ρ ↔ ∀ π, infOnPath ρ π ∈ B.toMuller.accept :=
  Iff.rfl

/-- **Büchi-to-Muller conversion preserves the accepted trees.** A tree $t$ is accepted by a Büchi
tree automaton $B$ exactly when it is accepted by the Muller tree automaton of $B$.

Source: derived here. -/
theorem language_toMuller (B : BuchiTreeAutomaton Q A) : B.toMuller.language = B.language :=
  Set.ext fun _ => Iff.rfl

end BuchiTreeAutomaton

namespace RabinTreeAutomaton

variable [Finite Q] [Finite A]

/-- **Muller presentation of a Rabin tree automaton.** The Muller tree automaton with the
initial state and the transitions of a Rabin tree automaton $R$ whose accepting family consists of
the sets of states that meet $E$ and miss $F$ for some Rabin pair $(E, F)$ of $R$.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May 1996
(proof of Proposition 5.3, p. 29, and p. 44, after Definition 6.1) (not read; unverified). -/
def toMuller (R : RabinTreeAutomaton Q A) : MullerTreeAutomaton Q A where
  initial := R.initial
  trans := R.trans
  accept := {X | ∃ p ∈ R.accept, (X ∩ p.1).Nonempty ∧ X ∩ p.2 = ∅}

/-- **Successful runs of a Rabin tree automaton via its Muller presentation.** A run $\rho$ of
a Rabin tree automaton $R$ is successful exactly when, on every path $\pi$ of the binary tree, the
set of states occurring infinitely often along $\pi$ belongs to the accepting family of the Muller
presentation of $R$, that is, meets $E$ and misses $F$ for some Rabin pair $(E, F)$ of $R$.

Source: derived here. -/
theorem isSuccessful_iff (R : RabinTreeAutomaton Q A) (ρ : Node → Q) :
    R.IsSuccessful ρ ↔ ∀ π, infOnPath ρ π ∈ R.toMuller.accept :=
  Iff.rfl

/-- **Rabin-to-Muller conversion preserves the accepted trees.** A tree $t$ is accepted by a Rabin
tree automaton $R$ exactly when it is accepted by the Muller tree automaton of $R$.

Source: derived here. -/
theorem language_toMuller (R : RabinTreeAutomaton Q A) : R.toMuller.language = R.language :=
  Set.ext fun _ => Iff.rfl

end RabinTreeAutomaton

namespace StreettTreeAutomaton

variable [Finite Q] [Finite A]

/-- **Muller presentation of a Streett tree automaton.** The Muller tree automaton with the
initial state and the transitions of a Streett tree automaton $S$ whose accepting family consists
of the sets of states that meet $F$ for every Streett pair $(E, F)$ of $S$ such that they meet
$E$.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May 1996
(proof of Proposition 5.3, p. 29, and p. 44, after Definition 6.1) (not read; unverified). -/
def toMuller (S : StreettTreeAutomaton Q A) : MullerTreeAutomaton Q A where
  initial := S.initial
  trans := S.trans
  accept := {X | ∀ p ∈ S.accept, (X ∩ p.1).Nonempty → (X ∩ p.2).Nonempty}

/-- **Successful runs of a Streett tree automaton via its Muller presentation.** A run $\rho$
of a Streett tree automaton $S$ is successful exactly when, on every path $\pi$ of the binary
tree, the set of states occurring infinitely often along $\pi$ belongs to the accepting family of
the Muller presentation of $S$, that is, meets $F$ for every Streett pair $(E, F)$ of $S$ such
that it meets $E$.

Source: derived here. -/
theorem isSuccessful_iff (S : StreettTreeAutomaton Q A) (ρ : Node → Q) :
    S.IsSuccessful ρ ↔ ∀ π, infOnPath ρ π ∈ S.toMuller.accept :=
  Iff.rfl

/-- **Streett-to-Muller conversion preserves the accepted trees.** A tree $t$ is accepted by a
Streett tree automaton $S$ exactly when it is accepted by the Muller tree automaton of $S$.

Source: derived here. -/
theorem language_toMuller (S : StreettTreeAutomaton Q A) : S.toMuller.language = S.language :=
  Set.ext fun _ => Iff.rfl

end StreettTreeAutomaton

namespace ParityTreeAutomaton

variable [Finite Q] [Finite A]

/-- **Muller presentation of a parity tree automaton.** The Muller tree automaton with the
initial state and the transitions of a parity tree automaton $P$ with the chain
$E_1 \subset F_1 \subset \dots \subset E_n \subset F_n$ whose accepting family consists of the
sets of states that miss $E_k$ and meet $F_k$ for some $k$.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, May 1996
(the paragraph after Definition 6.4, p. 46) (not read; unverified). -/
def toMuller (P : ParityTreeAutomaton Q A) : MullerTreeAutomaton Q A where
  initial := P.initial
  trans := P.trans
  accept := {X | ∃ k : Fin P.n, X ∩ P.E k = ∅ ∧ (X ∩ P.F k).Nonempty}

/-- **Successful runs of a parity tree automaton via its Muller presentation.** A run $\rho$ of
a parity tree automaton $P$ with the chain $E_1 \subset F_1 \subset \dots \subset E_n \subset F_n$
is successful exactly when, on every path $\pi$ of the binary tree, the set of states occurring
infinitely often along $\pi$ belongs to the accepting family of the Muller presentation of $P$,
that is, misses $E_k$ and meets $F_k$ for some $k$.

Source: derived here. -/
theorem isSuccessful_iff (P : ParityTreeAutomaton Q A) (ρ : Node → Q) :
    P.IsSuccessful ρ ↔ ∀ π, infOnPath ρ π ∈ P.toMuller.accept :=
  Iff.rfl

/-- **Parity-to-Muller conversion preserves the accepted trees.** A tree $t$ is accepted by a parity
tree automaton $P$ exactly when it is accepted by the Muller tree automaton of $P$.

Source: derived here. -/
theorem language_toMuller (P : ParityTreeAutomaton Q A) : P.toMuller.language = P.language :=
  Set.ext fun _ => Iff.rfl

end ParityTreeAutomaton

end Cslib.Logic.TreeAutomata
