# Parys's solver separates bounded dominions

Let $U$ induce a subgame of a finite max-parity game with positive priorities and no
self-loops. Let $d$ be a nonnegative integer bounding all priorities in $U$, let $P$
be the player of parity $d \bmod 2$, and let $Q$ be the other player. For any
nonnegative integer bounds $a,b$, put $W=S(U,d,a,b)$ for the result of
[Parys's solver](parys-recursive-solver.md).

For every $D \subseteq U$:

- If $D$ is a dominion of $P$ in $U$ and $|D| \le a$, then $D \subseteq W$.
- If $D$ is a dominion of $Q$ in $U$ and $|D| \le b$, then $D \cap W=\emptyset$.

The bounds concern the dominions, not the size of $W$. At $a=b=|U|$, the result is
exactly the winning region of $P$ in $U$, and $U \setminus W$ is that of $Q$.

## Depends on

- [Parys's recursive solver with two size bounds](parys-recursive-solver.md)
- [Dominions in parity subgames](dominions-in-parity-subgames.md)
- [Winning region of a parity game](../../parity-games/winning-region.md)

## Proof depends on

- [Dominions after attractor removal](dominions-after-attractor-removal.md)
- [A subdominion avoiding the top priority](a-subdominion-avoiding-the-top-priority.md)
- [Winning regions are traps for the opponent](../../parity-games/is-trap-winning-region.md)
- [Winning strategies keep winning along allowed moves](../../parity-games/of-move.md)
- [Finite parity games are positionally determined](../../parity-games/finite-parity-games-are-positionally-determined.md)
- [The winning regions of the two players are disjoint](../../parity-games/disjoint-winning-region.md)

## Sources

- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [*A Recursive Approach to Solving Parity Games in Quasipolynomial Time*](https://lmcs.episciences.org/8953), *Logical Methods in Computer Science* 18(1:8), 2022, §2, p. 8:3 (winning regions as dominions), and §4.2, Lemma 4.1 and the full-size specialization just before it, pp. 8:9–8:10.
- P. Parys, [*Parity Games: Zielonka’s Algorithm in Quasi-Polynomial Time*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2019.10), *MFCS 2019*, LIPIcs 138, §6, Lemma 6.1 and the discussion on pp. 10:7–10:8.
- J. Fearnley and N. Fijalkow, “Parity Games”, in N. Fijalkow (ed.), [*Games on Graphs: From Logic and Automata to Algorithms*](https://arxiv.org/abs/2305.10546v2), Cambridge University Press, 2026, §2.1, Theorem 2.1 (positional determinacy; numbering of arXiv:2305.10546v2).
