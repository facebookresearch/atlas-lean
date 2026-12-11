# A dominion disjoint from the opponent's target survives attraction

Let $G$ be a finite loopless parity game with no dead ends and positive priorities. Suppose $D$ is a dominion for player $P$: from every vertex in $D$, $P$ can ensure that play stays in $D$ and wins the parity condition. Let $X$ be a set of vertices disjoint from $D$, and let $A$ be the attractor of $X$ for the **opponent** of $P$ in $G$. Then $D\cap A=\varnothing$, and the whole set $D$ is still a dominion for $P$ in the subgame induced by the vertices outside $A$.

## Depends on

- [Dominion in a parity game](parity-game-dominion.md)
- [Attractor](../../parity-games/attractor.md)

## Proof depends on

- [Characterization of the attractor](../../parity-games/mem-attractor-iff.md)

## Sources

- P. Parys, [“Parity Games: Zielonka's Algorithm in Quasi-Polynomial Time”](https://doi.org/10.4230/LIPIcs.MFCS.2019.10), MFCS 2019, Fact 6.3 and its proof, p. 10:8.
- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [“A Recursive Approach to Solving Parity Games in Quasipolynomial Time”](https://doi.org/10.46298/lmcs-18(1:8)2022), LMCS 18(1), 2022, Lemma 2.1.
