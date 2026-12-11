# The bounded solver separates small dominions

Let $G$ be a finite parity game without dead ends or self-loops, with positive priorities at most $h$. Let $P$ be the player of the parity of $h$, and $Q$ the other player. For nonnegative integer bounds $a,b$, let $W$ be the output of Parys's procedure $S_P(G,h,a,b)$, which searches at bounds $a$ for $P$ and $b$ for $Q$. A dominion for a player is a set from each of whose vertices that player can win without leaving the set. For every set $D$ of vertices of $G$:

- If $D$ is a dominion for $P$ and $|D|\le a$, then $D\subseteq W$.
- If $D$ is a dominion for $Q$ and $|D|\le b$, then $D\cap W=\varnothing$.

There is no membership guarantee for vertices in neither kind of small dominion; in particular, $a$ is not an upper bound on the size of $W$.

## Depends on

- [Parys's size-bounded recursive parity solver](parys-bounded-solver.md)
- [Dominion in a parity game](parity-game-dominion.md)

## Proof depends on

- [Restricting a dominion outside its player's attractor](restrict-dominion-outside-own-attractor.md)
- [A dominion disjoint from the opponent's target survives attraction](dominion-disjoint-from-opponent-target.md)
- [A subdominion avoiding the top opposing priority](subdominion-avoiding-top-priority.md)

## Sources

- P. Parys, [“Parity Games: Zielonka's Algorithm in Quasi-Polynomial Time”](https://doi.org/10.4230/LIPIcs.MFCS.2019.10), MFCS 2019, Lemma 6.1 and its proof, pp. 10:7–10:10.
- J. Fearnley and N. Fijalkow, “Parity Games”, in N. Fijalkow (ed.), [*Games on Graphs*](https://doi.org/10.1017/9781009500678), Cambridge University Press, 2026, §2.2, Lemma 2.3 in [arXiv:2305.10546v2](https://arxiv.org/abs/2305.10546v2).
- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [“A Recursive Approach to Solving Parity Games in Quasipolynomial Time”](https://doi.org/10.46298/lmcs-18(1:8)2022), LMCS 18(1), 2022, Lemma 4.1 (both players; proof using the subdominion lemma).
