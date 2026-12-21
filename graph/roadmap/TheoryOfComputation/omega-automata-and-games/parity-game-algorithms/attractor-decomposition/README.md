# Quasipolynomial attractor decomposition

Parys's variant of Zielonka's recursive algorithm computes both winning regions of a
finite parity game on $n$ vertices in worst-case time $n^{O(\log n)}$. Every vertex
has a successor, and the largest priority seen infinitely often determines the winner.
The empty game has two empty winning regions. The bound counts word-RAM operations
on lists of vertices and moves, with a vertex, a move index or an input priority
fitting in one word.

## Idea

A dominion is a set of vertices where a player can keep the play and win. A recursive
call separates dominions up to two size bounds, one for each player. Its answer must
include the current player's dominions up to the first bound and avoid the opponent's
dominions up to the second. Only one search in each nontrivial call uses the
opponent's full bound. The others use half that bound, rounded down.

## Statements

- [Quasipolynomial time by attractor decomposition](quasipolynomial-time-by-attractor-decomposition.md)
- [Dominions in parity subgames](dominions-in-parity-subgames.md)
- [Dominions after attractor removal](dominions-after-attractor-removal.md)
- [A subdominion avoiding the top priority](a-subdominion-avoiding-the-top-priority.md)
- [Parys's recursive solver with two size bounds](parys-recursive-solver.md)
- [Parys's solver separates bounded dominions](parys-dominion-guarantees.md)
- [Bounding the recursion tree of Parys's solver](parys-recursion-bound.md)
- [Subdividing moves between Odd's vertices](subdividing-moves-between-odd-vertices.md)

## Sources

- P. Parys, [*Parity Games: Zielonka’s Algorithm in Quasi-Polynomial Time*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2019.10), *MFCS 2019*, §§3–4, Figure 1 and Algorithms 1–2.
- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [*A Recursive Approach to Solving Parity Games in Quasipolynomial Time*](https://lmcs.episciences.org/8953), *Logical Methods in Computer Science* 18(1:8), 2022, §4.2, proof of Lemma 4.1(ii), p. 8:10.
