# A finite-module test for integral dependence over an ideal

Let $x\in R$ and let $I$ be an ideal of a commutative ring $R$ with identity. Then
$x$ is integral over $I$ if and only if there exists a finitely generated $R$-module
$M$ with the following two properties:

- $xM\subseteq IM$;
- for each $a\in R$ annihilating $M$, some positive power of $x$ annihilates $a$,
  that is, $ax^k=0$ for some $k\geq1$.

If $I$ is finitely generated and contains a nonzerodivisor, there is a second
equivalent test: there exists a finitely generated faithful $R$-module $M$ with
$IM=(I+(x))M$. Here faithful means that the annihilator of $M$ is zero.

## Depends on

- [Integral dependence over an ideal](integral-over-an-ideal.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Proof depends on

- [The reduction test for adjoining one element to an ideal](one-element.md)

## Sources

- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), London Mathematical Society Lecture Note Series 336, author-hosted PDF of July 5, 2024, Corollary 1.1.8 and its proof, pp. 4–5.
