# Quasipolynomial time by attractor decomposition

There is a recursive attractor-decomposition algorithm of McNaughton–Zielonka type
that computes **both winning regions** of every finite [parity game](../../parity-games/parity-game.md)
on $n$ vertices in worst-case time

$$
n^{O(\log n)}.
$$

Every vertex has a successor, and the largest priority recurring infinitely often
determines the winner. The bound is asymptotic in $n$; the empty game has two empty
regions. Time counts word-RAM operations, with vertices and moves given by lists and
room in a word for a vertex, a move index or an input priority.

The algorithm uses two bounds on dominion sizes. Each call that enters the recursion
makes just one opponent search at full precision and uses half the opponent's bound,
rounded down, for the other searches. The [recursive routine](parys-recursive-solver.md) of Parys
uses positive priorities and a loop-free arena. These are conventions for that routine,
not restrictions on the games in the theorem.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Winning region of a parity game](../../parity-games/winning-region.md)
- [Attractor](../../parity-games/attractor.md)
- [Dominions in parity subgames](dominions-in-parity-subgames.md)
- [Parys's recursive solver with two size bounds](parys-recursive-solver.md)
- [Word-RAM operations](../../../fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Correctness of Zielonka's recursive solver](../zielonka-solver-wanted.md)
- [Subdividing moves between Odd's vertices](subdividing-moves-between-odd-vertices.md)
- [Dual parity game](../../parity-games/dual-game.md)
- [Bound on compressed priorities](../../parity-games/priority-compressed-lt.md)
- [Priority compression preserves and reflects the order of priorities](../../parity-games/priority-compressed-lt-iff.md)
- [Priority compression preserves parity](../../parity-games/priority-compressed-mod-two.md)
- [Parys's solver separates bounded dominions](parys-dominion-guarantees.md)
- [Bounding the recursion tree of Parys's solver](parys-recursion-bound.md)
- [Linear-time computation of attractors](../../muller-rabin-and-streett-games/reachability-and-safety-games.md)

## Sources

- J. Fearnley and N. Fijalkow, “Parity Games”, in N. Fijalkow (ed.), [*Games on Graphs: From Logic and Automata to Algorithms*](https://arxiv.org/abs/2305.10546v2), Cambridge University Press, 2026. Numbering of arXiv:2305.10546v2: §2.2, Theorem 2.2, Algorithm 2.3, Lemma 2.3 and the time analysis on p. 68; p. 96 for attribution to Parys. See also N. Fijalkow, “Introduction”, §§1.1 and 1.12 for the arena and cost model.
- P. Parys, [*Parity Games: Zielonka’s Algorithm in Quasi-Polynomial Time*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2019.10), *MFCS 2019*, LIPIcs 138, §§2, 4–6 (the loop-free version, its recursion tree and correctness).
