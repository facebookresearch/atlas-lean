# Quasipolynomial time by recursive attractor decomposition

There is a variant of the McNaughton–Zielonka recursive attractor algorithm that computes both winning regions of any finite parity game with $n$ vertices in time $n^{O(\log n)}$. The arena has no dead ends; the owner of the current vertex chooses the move, and Even wins exactly when the largest priority seen infinitely often is even. A player's winning region is the set of starting vertices from which that player can ensure a win.

On the loopless arena, Parys starts the bounded solver with both size bounds equal to the number of remaining vertices. Each player's whole winning region is a dominion, so the small-dominion guarantee includes the moving player's entire winning region and excludes the opponent's. The two regions partition the arena. The time analysis counts the recursion tree, with a polynomial amount of work on attractors at each node. Priority labels can be compressed in increasing order while preserving parity, so the priority bound is linear in the number of vertices.

## Depends on

- [Parity game](../parity-games/parity-game.md)
- [Winning region of a parity game](../parity-games/winning-region.md)
- [Parys's size-bounded recursive parity solver](parys-bounded-solver.md)

## Proof depends on

- [Removing self-loops before solving a parity game](self-loop-preprocessing.md)
- [The bounded solver separates small dominions](parys-small-dominion-guarantee.md)
- [Uniform positional winning strategies on winning regions](../parity-games/uniform-positional-winning-strategies-on.md)
- [The recursion-tree bound for Parys's solver](parys-recursion-tree-bound.md)
- [Linear-time computation of reachability winning regions](../muller-rabin-and-streett-games/reachability-and-safety-games.md)
- [Bound on compressed priorities](../parity-games/priority-compressed-lt.md)
- [Priority compression preserves order](../parity-games/priority-compressed-lt-iff.md)
- [Priority compression preserves parity](../parity-games/priority-compressed-mod-two.md)

## Sources

- J. Fearnley and N. Fijalkow, “Parity Games”, in N. Fijalkow (ed.), [*Games on Graphs: From Logic and Automata to Algorithms*](https://doi.org/10.1017/9781009500678), Cambridge University Press, 2026. Numbering of [arXiv:2305.10546v2](https://arxiv.org/abs/2305.10546v2): §2.2, Theorem 2.2, Algorithm 2.3, Lemma 2.3 and the time analysis on p. 68; §2.6 credits the algorithm to Parys.
- P. Parys, [“Parity Games: Zielonka's Algorithm in Quasi-Polynomial Time”](https://doi.org/10.4230/LIPIcs.MFCS.2019.10), MFCS 2019, §§4–6 (bounded recursion, call count and full-precision correctness).
- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [“A Recursive Approach to Solving Parity Games in Quasipolynomial Time”](https://doi.org/10.46298/lmcs-18(1:8)2022), LMCS 18(1), 2022, §4.3, Theorem 4.2 (the original algorithm).
