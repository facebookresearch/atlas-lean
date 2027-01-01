# Bounding the recursion tree of Parys's solver

Fix an integer $n \ge 1$. In the entire recursion tree of [Parys's solver](parys-recursive-solver.md),
count a call, even the root, exactly when its arena is nonempty and its first bound
exceeds one. Let $R(d,\ell)$ be the maximum count over initial
calls $S(U,d,a,b)$ on subgames with at most $n$ vertices, no self-loops and priorities
in $\{1,\ldots,d\}$, with positive integer bounds $a,b$ satisfying

$$
\ell=\lfloor\log_2 a\rfloor+\lfloor\log_2 b\rfloor.
$$

Here $d,\ell$ are nonnegative integers. A child whose first bound is zero contributes
nothing. We have $R(0,\ell)=R(d,0)=0$, and for $d,\ell\ge 1$,

$$
R(d,\ell)\le 1+nR(d-1,\ell-1)+R(d-1,\ell).
$$

Only one round uses the full second bound. The resulting estimate is

$$
R(d,\ell)\le n^\ell\binom{d+\ell}{\ell}-1.
$$

For initial bounds $a=b=n$, the index $\ell$ is $2\lfloor\log_2 n\rfloor$.

## Depends on

- [Parys's recursive solver with two size bounds](parys-recursive-solver.md)

## Proof depends on

- [The attractor is a fixed point](../../parity-games/union-cpre-attractor.md)

## Sources

- P. Parys, [*Parity Games: Zielonka’s Algorithm in Quasi-Polynomial Time*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2019.10), *MFCS 2019*, LIPIcs 138, §5, p. 10:7, inequality (1) and the binomial estimate following it (counting nontrivial invocations only).
