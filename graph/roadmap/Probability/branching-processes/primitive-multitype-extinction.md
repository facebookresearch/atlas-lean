# Extinction criterion for primitive multitype Galton–Watson processes

Consider a Galton–Watson process with $K\ge 1$ types. Individuals
reproduce independently. Each individual of type $i$ has the same
offspring law on $\mathbb N^K$, with $X^{(i)}_j$ counting its children
of type $j$. Assume the [mean matrix](galton-watson-process/mean-matrix.md)
$M=(\mathbb E X^{(i)}_j)_{i,j=1}^K$ has finite entries and is primitive,
meaning that some power $M^k$ with $k\ge 1$ has all entries positive.
No higher moments are required.

Let $\rho>0$ be the spectral radius of $M$ over $\mathbb C$, its Perron
root. Let $q_i$ be the [probability of eventual extinction](galton-watson-process/extinction-prob-2.md)
starting from a single individual of type $i$.

- If $\rho>1$, then $q_i<1$ for every type $i$.
- If $\rho<1$, then $q_i=1$ for every type $i$.
- If $\rho=1$, then $q_i=1$ for every type $i$ unless
  $\sum_{j=1}^K X^{(i)}_j=1$ almost surely for every type $i$.
  In that exceptional case $q_i=0$ for every type $i$.

## Depends on

- [Generation laws of a multitype Galton–Watson process](galton-watson-process/law-2.md)
- [Mean matrix of a multitype Galton–Watson process](galton-watson-process/mean-matrix.md)
- [Extinction probabilities of a multitype Galton–Watson process](galton-watson-process/extinction-prob-2.md)
- [Complexification of a real matrix](../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/to-complex-matrix.md)
- [Perron root of a primitive nonnegative matrix](../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md) for positive left and right eigenvectors
- [Multitype offspring generating function](galton-watson-process/gen-fun.md)
- [Multitype extinction probabilities are a fixed point](galton-watson-process/gen-fun-extinction-prob.md)
- [Comparison for multitype extinction probabilities](galton-watson-process/extinction-prob-le-of-gen-fun-le.md)
- [Sharp mean bound and its equality criterion](multitype-generating-function-bound.md)
- [Inward derivatives at one](multitype-generating-function-derivative.md)

## Expansion

For $\rho>1$ the relevant direction at the vector of ones is a positive
right eigenvector. For $\rho\le 1$ the comparison pairs the survival
vector $\mathbf 1-q$ with a positive left eigenvector. The critical case
requires ruling out childless individuals once every type has at most
one child almost surely.

## Sources

- E. Milliken, "The probability of extinction of ISAv in one and two patches", arXiv:1611.04406 (2016), <https://doi.org/10.48550/arXiv.1611.04406>, Theorem 2.1 (not read; unverified), for a criterion of this kind.

The form given here and its proof are derived here.
