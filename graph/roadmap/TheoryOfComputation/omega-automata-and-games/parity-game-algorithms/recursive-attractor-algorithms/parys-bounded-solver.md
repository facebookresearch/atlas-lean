# Parys's size-bounded recursive parity solver

Let $G$ be a finite parity game with no dead ends and no self-loops. Its priorities are positive integers at most $h$. Let $P$ be Even if $h$ is even and Odd otherwise, and let $Q$ be the other player. Write $S_P(G,h,a,b)$ for the following procedure, with nonnegative integer size bounds $a$ for $P$ and $b$ for $Q$. Its output is a set of vertices. If $G$ is empty or $a\le 1$, return the empty set.

Otherwise start with $K=G$. A **step with bound $t$** does the following:

1. In $K$, form the $P$-attractor of the vertices with priority $h$. Let $H$ be the subgame induced by its complement.
2. Set $Y=S_Q(H,h-1,t,a)$. The first size bound now belongs to $Q$, the player making this recursive call.
3. Replace $K$ by the subgame obtained by removing the $Q$-attractor of $Y$ **in $K$**, not in $H$. The step reports $Y$.

First perform steps with $t=\lfloor b/2\rfloor$ until one reports the empty set. Then perform one step with $t=b$. While the last step reported a nonempty set, perform another step with $t=\lfloor b/2\rfloor$. Return the vertices of the remaining game $K$.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Attractor](../../parity-games/attractor.md)

## Proof depends on

- [The complement of an attractor is a trap](../../parity-games/is-trap-compl-attractor.md): after either attractor is removed, every surviving vertex has a surviving successor.

## Sources

- P. Parys, [“Parity Games: Zielonka's Algorithm in Quasi-Polynomial Time”](https://doi.org/10.4230/LIPIcs.MFCS.2019.10), MFCS 2019, §2 (arena convention), §3, p. 10:5 (removing an attractor leaves a game), and §4, Algorithm 2, p. 10:6 (including the dual procedure).
- J. Fearnley and N. Fijalkow, “Parity Games”, in N. Fijalkow (ed.), [*Games on Graphs: From Logic and Automata to Algorithms*](https://doi.org/10.1017/9781009500678), Cambridge University Press, 2026, §2.2, Algorithm 2.3 in [arXiv:2305.10546v2](https://arxiv.org/abs/2305.10546v2) (the three phases; the boundary and loop tests above follow Parys).
