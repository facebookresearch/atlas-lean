# Parys's recursive solver with two size bounds

Let $G$ be a finite max-parity game with positive integer priorities and no self-loops.
Write $U$ for the vertex set of an induced subgame: every vertex of $U$ has a successor
in $U$, and only moves within $U$ are available. Let $d \ge 0$ be an integer upper bound
on priorities in $U$. Player $P$ is Even for even $d$ and Odd for odd $d$; write $Q$
for the opponent. The call $S(U,d,a,b)$ returns a subset of $U$. Its two nonnegative
integer bounds $a,b$ refer to $P,Q$, respectively.

If $U=\emptyset$ or $a \le 1$, return $\emptyset$. Otherwise start with $L=U$.
For a set $T \subseteq L$ write $A_R^L(T)$ for the attractor of $T$ for player $R$
in the current subgame on $L$. One round with bound $c$ consists of three operations:

1. Form $H=L \setminus A_P^L(\{v\in L : \Omega(v)=d\})$, where $\Omega$ is the priority function.
2. Compute $X=S(H,d-1,c,a)$. The player for this call is $Q$.
3. Replace $L$ by $L \setminus A_Q^L(X)$, using the arena from before the round, not $H$.

Run rounds with $c=\lfloor b/2\rfloor$ until one returns $X=\emptyset$. Run exactly
one round with $c=b$. If its $X$ is nonempty, resume rounds with $c=\lfloor b/2\rfloor$
until $X=\emptyset$. Return the remaining $L$.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Opponent](../../parity-games/opponent.md)
- [Attractor](../../parity-games/attractor.md)

## Proof depends on

- [The complement of an attractor is a trap](../../parity-games/is-trap-compl-attractor.md)
- [The attractor is a fixed point](../../parity-games/union-cpre-attractor.md)

## Sources

- P. Parys, [*Parity Games: Zielonka’s Algorithm in Quasi-Polynomial Time*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2019.10), *MFCS 2019*, LIPIcs 138, §§2–4, in particular Algorithm 2, p. 10:6 (including its stopping condition and the convention excluding self-loops).
- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [*A Recursive Approach to Solving Parity Games in Quasipolynomial Time*](https://lmcs.episciences.org/8953), *Logical Methods in Computer Science* 18(1:8), 2022, §§4.1–4.2, Algorithm 2 and the termination argument on p. 8:10.
