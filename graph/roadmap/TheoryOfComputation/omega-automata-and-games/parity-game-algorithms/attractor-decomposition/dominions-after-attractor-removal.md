# Dominions after attractor removal

Let $G$ be a finite max-parity game with positive priorities, no self-loops and no dead
ends. In a subgame on $U$, let $D$ be a [dominion](dominions-in-parity-subgames.md)
of player $P$. Write $Q$ for the other player. For $X \subseteq U$, let $A_R$ be the
[attractor](../../parity-games/attractor.md) of $X$ for player $R$ computed in $U$.

- In the subgame on $U \setminus A_P$, the set $D \setminus A_P$ is a dominion of $P$.
- If $D \cap X = \emptyset$, then $D \cap A_Q = \emptyset$ and the whole of $D$ is a
  dominion of $P$ in the subgame on $U \setminus A_Q$.

## Depends on

- [Dominions in parity subgames](dominions-in-parity-subgames.md)
- [Attractor](../../parity-games/attractor.md)
- [Opponent](../../parity-games/opponent.md)

## Proof depends on

- [The complement of an attractor is a trap](../../parity-games/is-trap-compl-attractor.md)
- [Traps disjoint from a set avoid its attractor](../../parity-games/disjoint-attractor.md)

## Sources

- P. Parys, [*Parity Games: Zielonka’s Algorithm in Quasi-Polynomial Time*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2019.10), *MFCS 2019*, LIPIcs 138, §6, Facts 6.2 and 6.3, p. 10:8.
