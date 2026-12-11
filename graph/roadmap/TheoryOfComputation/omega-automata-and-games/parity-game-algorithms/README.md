# Parity game algorithms

Algorithms for computing the winning regions of finite parity games, and the limits of the known approaches. Parity
games are solvable in quasipolynomial time, by play summaries (reachability games on a product with one player's statistics, or, with the
opponent's statistics, a strong separating safety automaton of quasipolynomial size), by
progress measures over quasipolynomial universal trees, and by a quasipolynomial variant of the recursive attractor
algorithm; every strong separating safety automaton contains a universal tree, which bounds that use of separating automata from
below. Whether parity games can be solved in polynomial time is open. The games themselves, attractors and
positional determinacy are in [parity games](../parity-games/README.md).

- [Separating automata for parity games](separating-automata-for-parity-games.md)
- [Solving parity games with a separating automaton](solving-parity-games-with-a-separating-automaton.md)
- [i-sequences and records](i-sequences-and-records.md)
- [Long i-sequences detect the winner of a positional play](i-sequences-detect-the-winner-of-positional-plays.md)
- [Records witness i-sequences](records-witness-i-sequences.md)
- [The record automaton decides parity games](the-record-automaton-decides-parity-games.md)
- [Parity games are solvable in quasipolynomial time](parity-games-are-solvable-in-quasipolynomial-time.md)
- [Parity games with few priorities are solvable in polynomial time](parity-games-with-few-priorities-are-solvable-in.md)
- [Ordered and universal trees](ordered-and-universal-trees/README.md)
- [Progress measures](progress-measures/README.md)
- [Separating automata and universal trees have the same size](separating-automata-and-universal-trees-have-the-same.md)
- [Quasipolynomial lower bound on separating safety automata](quasipolynomial-lower-bound-on-separating-safety-automata.md)
- [Strategy improvement for parity games](strategy-improvement-for-parity-games.md)
- [Polynomial-time solvability of parity games](polynomial-time-solvability-of-parity-games.md)

## Parys's attractor decomposition

In the [McNaughton–Zielonka recursion](zielonka-solve.md), an opponent's winning region found by a recursive call is removed together with its attractor. The removed sets are disjoint: at most one can contain more than half the original vertices. Parys uses two size bounds to exploit this observation. Each search halves the opponent's bound except for one full-bound search between the two loops. Fearnley and Fijalkow explain this modification in [*Games on Graphs*, Chapter 2, §2.2](https://arxiv.org/abs/2305.10546v2); the [correctness of the classical solver](zielonka-solver-wanted.md) and the bounded solver's invariant are distinct results.

- [Dominion in a parity game](parity-game-dominion.md)
- [Restricting a dominion outside its player's attractor](restrict-dominion-outside-own-attractor.md)
- [A dominion disjoint from the opponent's target survives attraction](dominion-disjoint-from-opponent-target.md)
- [A subdominion avoiding the top opposing priority](subdominion-avoiding-top-priority.md)
- [Removing self-loops before solving a parity game](self-loop-preprocessing.md)
- [Parys's size-bounded recursive parity solver](parys-bounded-solver.md)
- [The bounded solver separates small dominions](parys-small-dominion-guarantee.md)
- [The recursion-tree bound for Parys's solver](parys-recursion-tree-bound.md)
- [Quasipolynomial time by recursive attractor decomposition](quasipolynomial-time-by-attractor-decomposition.md)

## Zielonka's recursive solver

- [Zielonka's recursive parity game solver](zielonka-solve.md)
- [Correctness of Zielonka's recursive solver](zielonka-solver-wanted.md)

## Parity Records

- [Checking an i-sequence by interval maxima](is-isequence-iff-interval-sup.md)
- [Characterization of the record threshold](record-top-eq-iff.md)
- [Recognizing the initial record](eq-initial-iff.md)
- [Computing the updated entries from the eligible indices](update-entry-of-eligible.md)
- [When an update declares a win](declared-win-update-iff.md)

## Separating automata for parity games

- [Satisfies Parity From iff all Reachable Closed Walks Even](satisfies-parity-from-iff-all-reachable.md)
- [Accepts iff](accepts-iff.md)

## Ordered trees and progress measures

- [Progress measures are the pre-fixed points of the progress operator](is-tree-progress-measure-iff-le-and-mono.md)
