# Relative global complete intersection

Let $R$ be a commutative ring with identity and let $S$ be a commutative $R$-algebra. A presentation of $S$ by $n$ variables and $c$ equations is an isomorphism of $R$-algebras $S\cong R[x_1,\ldots,x_n]/(f_1,\ldots,f_c)$ with integers $n,c\geq0$ and equations $f_1,\ldots,f_c$ in the [polynomial ring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md) $R[x_1,\ldots,x_n]$. For a prime ideal $\mathfrak p$ of $R$, the fibre of $\operatorname{Spec}S\to\operatorname{Spec}R$ over $\mathfrak p$ is the set of primes of $S$ that contract to $\mathfrak p$, with the topology it has as a subspace of [$\operatorname{Spec}S$](prime-spectrum-of-a-ring.md).

The algebra $S$, or the ring map $R\to S$, is a *relative global complete intersection* if it has a presentation, by $n$ variables and $c$ equations say, for which the fibre over every prime ideal of $R$ is either empty or of [Krull dimension](krull-dimension-at-a-point.md) $n-c$. One such presentation is enough. The numbers $n$ and $c$ are those of the presentation and do not depend on $\mathfrak p$.

## Depends on

- [Prime spectrum and residue fields of a ring](prime-spectrum-of-a-ring.md)
- [Krull dimension of a scheme at a point](krull-dimension-at-a-point.md), for the dimension of a topological space
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

None.

## Related results

- [Dimension of a relative global complete intersection over a field](relative-global-complete-intersection-dimension.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.136, Definition 10.136.5, <https://stacks.math.columbia.edu/tag/00SP>.
