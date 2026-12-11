# Recursive attractor algorithms for parity games

In the McNaughton–Zielonka recursion, an opponent's winning region found by a recursive call is removed together with its attractor. The removed sets are disjoint: at most one contains more than half the original vertices. Parys uses two size bounds to exploit this observation. Each search halves the opponent's bound except for one full-bound search between the two loops. See Fearnley and Fijalkow, [*Games on Graphs*, Chapter 2, §§2.1–2.2](https://arxiv.org/abs/2305.10546v2).

## The classical solver

- [Zielonka's recursive parity game solver](zielonka-solve.md)
- [Correctness of Zielonka's recursive solver](zielonka-solver-wanted.md)

## Parys's bounded solver

- [Dominion in a parity game](parity-game-dominion.md)
- [Restricting a dominion outside its player's attractor](restrict-dominion-outside-own-attractor.md)
- [A dominion disjoint from the opponent's target survives attraction](dominion-disjoint-from-opponent-target.md)
- [A subdominion avoiding the top opposing priority](subdominion-avoiding-top-priority.md)
- [Removing self-loops before solving a parity game](self-loop-preprocessing.md)
- [Parys's size-bounded recursive parity solver](parys-bounded-solver.md)
- [The bounded solver separates small dominions](parys-small-dominion-guarantee.md)
- [The recursion-tree bound for Parys's solver](parys-recursion-tree-bound.md)
- [Quasipolynomial time by recursive attractor decomposition](quasipolynomial-time-by-attractor-decomposition.md)
