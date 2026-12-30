# Extinction criterion for primitive multitype Galton–Watson processes

Consider a multitype Galton–Watson process with types $1, \dots, K$, $K \ge 1$: every individual of type $i$ has, independently of all others, a random vector $X^{(i)} \in \mathbb N^K$ of children, counted by type. Suppose that the [mean matrix](galton-watson-process/mean-matrix.md) $M = (m_{ij})$, $m_{ij} = \mathbb E X^{(i)}_j$, is finite and primitive: some power $M^k$, $k \ge 1$, has only positive entries. Let $\rho > 0$ be the Perron root of $M$, and let $q_i$ be the [extinction probability](galton-watson-process/extinction-prob-2.md) of the process started from one individual of type $i$.

1. If $\rho > 1$, then $q_i < 1$ for all $i$.
2. If $\rho < 1$, then $q_i = 1$ for all $i$.
3. If $\rho = 1$, then $q_i = 1$ for all $i$, except if every individual of every type has exactly one child almost surely. In this exceptional case the process never dies out.

No moments beyond the means are assumed to be finite.

## Depends on

- [Mean matrix of a multitype Galton–Watson process](galton-watson-process/mean-matrix.md)
- [Extinction probabilities of a multitype Galton–Watson process](galton-watson-process/extinction-prob-2.md)
- [Multitype offspring generating function](galton-watson-process/gen-fun.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md), for positive eigenvectors on both sides
- [Multitype extinction probabilities are a fixed point](galton-watson-process/gen-fun-extinction-prob.md)
- [Comparison for multitype extinction probabilities](galton-watson-process/extinction-prob-le-of-gen-fun-le.md), for $\rho > 1$

## Expansion

A good expansion compares the generating function with the mean matrix near the vector $(1, \dots, 1)$. For $\rho \le 1$ it pairs the vector $1 - q$ with a positive left eigenvector of $M$.

## Sources

- E. Milliken, "The probability of extinction of ISAv in one and two patches", arXiv:1611.04406 (2016), <https://doi.org/10.48550/arXiv.1611.04406>, Theorem 2.1 (not read; unverified), for a criterion of this kind.

The form given here and its proof are derived here.
