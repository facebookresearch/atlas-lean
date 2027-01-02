# Recurrence for the number of weakly self-dual codes

Let $n$ be a positive even integer. For $1\le k\le n/2$, let $A_{n,k}$ count the
$k$-dimensional subspaces $C$ of $\mathbb F_2^n$ that contain the all-ones word
and satisfy $C\subseteq C^\perp$ for the binary dot product. Count distinct
subspaces, not equivalence classes under permutations of coordinates.
Then $A_{n,1}=1$ and, for every integer $1\le k<n/2$,

$$
\frac{A_{n,k+1}}{A_{n,k}}=\frac{2^{n-2k}-1}{2^k-1}.
$$

The ratios are rational numbers. For $n=2$ only the initial value applies.

## Depends on

- [Weakly self-dual binary code](weakly-self-dual-binary-code.md)
- [Dual code](../../../InformationTheory/error-correcting-codes/linear-codes/dual.md)

## Proof depends on

- [Dimension of the dual code](../../../InformationTheory/error-correcting-codes/linear-codes/finrank-add-finrank-dual.md)
- [Number of codewords of a linear code](../../../InformationTheory/error-correcting-codes/linear-codes/card-filter-mem.md)
- [Adjoining a word in the dual but outside the code](weakly-self-dual-span-bijection.md)
- [Weakly self-dual hyperplanes of a weakly self-dual code](weakly-self-dual-hyperplane-count.md)

## Sources

- E. M. Rains and N. J. A. Sloane, [*Self-Dual Codes*](https://arxiv.org/abs/math/0208001v1), Handbook of Coding Theory (1998), arXiv:math/0208001v1, §2.2, p. 8, first proof of (5), initial value and successive ratio for $\sigma_{n,k}$.
