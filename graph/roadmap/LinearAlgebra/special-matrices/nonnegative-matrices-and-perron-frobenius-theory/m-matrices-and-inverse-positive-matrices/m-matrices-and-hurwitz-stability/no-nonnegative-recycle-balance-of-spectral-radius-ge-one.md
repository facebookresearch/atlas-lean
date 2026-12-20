# No nonnegative recycle balance at spectral radius at least one

Let $K$ be a real $n\times n$ matrix with nonnegative entries, where $n\ge 1$, and let $f\in\mathbb R^n$ have strictly positive entries. If the spectral radius of the complexification of $K$ is at least $1$, then there is no vector $x\in\mathbb R^n$ with nonnegative entries satisfying $x=f+Kx$. The hypothesis is strict positivity of each entry of $f$, not just $f\ne 0$.

## Depends on

- [Complexification of a real matrix](../../perron-frobenius-theorem/to-complex-matrix.md)

## Proof depends on

- [Spectral radius bound from a positive vector](spectral-radius-le-of-positive-vector.md)

## Sources

- A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994, Chapter 9, theorem (3.9), proof of (1) implies (3), and Chapter 6, Theorem 2.3, condition (I28). The proof takes a strictly positive demand vector in $(I-K)x=f$ to deduce semipositivity of $I-K$ and hence $\rho(K)<1$.
