# Invertible blocks of a rate matrix and reachability

Let $Q$ be a [rate matrix](is-rate-matrix.md) on a finite set $S=R\sqcup T$ with $R\ne\varnothing$, and write $Q_{UV}$ for the block with rows in $U$ and columns in $V$. Say that $R$ is *reachable* from $y\in S$ if there are $k\ge0$ and states $y=z_0,z_1,\ldots,z_k$ with $z_k\in R$ and $Q(z_{i-1},z_i)>0$ for $1\le i\le k$. A state with exit rate $0$ reaches only itself.

1. The matrix $-Q_{TT}$ is invertible if and only if $R$ is reachable from every $y\in T$.
2. In this case $B=(-Q_{TT})^{-1}$ has nonnegative entries, and each row of $BQ_{TR}$ has the sum $1$.
3. In this case a function $f:S\to\mathbb R$ with $f=0$ on $R$ and $(Qf)(y)=0$ for all $y\in T$ is $0$.

For $T=\varnothing$ the statements hold with the empty matrix, which is invertible.

## Depends on

- [Rate matrix](is-rate-matrix.md)

## Proof depends on

- [Rate matrix annihilates the constant vector](mul-vec-one.md)

## Expansion

Compare the criterion with the characterizations of nonsingular M-matrices in a book on nonnegative matrices. The proof is a minimum principle: a function that is superharmonic on $T$ and $0$ on $R$ has no negative minimum.

## Related results

- [A Z-matrix is a nonsingular M-matrix if and only if its inverse is nonnegative](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/z-matrix-is-a-nonsingular-m-matrix-iff-its-inverse-is-nonnegative.md)

## Sources

- A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in Applied Mathematics 9, SIAM, 1994, Chapter 6: background, for M-matrices.
- The statement in this form and its proof are derived here.
