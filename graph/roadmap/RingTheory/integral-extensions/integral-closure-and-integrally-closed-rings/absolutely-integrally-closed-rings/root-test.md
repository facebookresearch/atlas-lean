# A root test for absolute integral closedness

For a commutative ring $A$ with identity, the following are equivalent:

1. $A$ is absolutely integrally closed.
2. For every positive integer $n$ and every monic equation $T^n+a_{n-1}T^{n-1}+\cdots+a_0=0$ with $a_i\in A$, there exists a solution in $A$.

The second condition asks for one root of each such polynomial, not a root of the constant polynomial $1$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Absolutely integrally closed ring](definition.md)

## Proof depends on

- [Absolutely integrally closed ring](definition.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Expansion

The missing inputs are division by a monic linear factor at a root and reduction to the monic quotient of degree one less.

## Related results

- [The factor theorem for a linear polynomial](https://github.com/facebookresearch/atlas-lean/blob/2927f7ac04e896c75318a8f8ec0f34e4b10d1f75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Splitting over the coefficient semiring](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/splitting.md)

## Sources

- The Stacks Project, *More on Algebra*, section “Absolute integral closure,” [Tag 0DCM](https://stacks.math.columbia.edu/tag/0DCM), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex), single-root criterion, with the root condition on positive degrees.
- Rankeya Datta, [*Polygons in Quadratically Closed Rings and Properties of n-adically Closed Rings*](https://arxiv.org/pdf/1209.2220v1), arXiv:1209.2220v1 (2012), §2, p. 2 (positive natural numbers), and §6, Definition 6.10 and Remark 6.11, p. 9, for the distinction between one fixed positive degree and complete splitting.
