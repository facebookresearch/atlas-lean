# Convergence of growth roots for nonnegative bilinear systems is undecidable

Let $d\ge1$ be an integer, let $\ast:\mathbb{R}^d\times\mathbb{R}^d\to\mathbb{R}^d$ be a bilinear map with nonnegative rational coefficients in the standard coordinate bases, and let $s\in\mathbb{R}^d$ have nonnegative rational entries. For every integer $n\ge1$, let $g(n)$ be the maximum coordinate over the evaluations of all binary bracketings of $n$ copies of $s$ using $\ast$. At $n=1$ the only evaluation is $s$.

There is no algorithm that, given $d$ and the coefficients and seed entries encoded as integer numerators and positive integer denominators, halts on every such input and correctly decides whether the sequence $(g(n)^{1/n})_{n\ge1}$ converges in $\mathbb{R}$.

## Depends on

- [Bilinear systems, their combinations, and their growth rate](bilinear-systems-growth-rate.md)
- [Rational Data](rational-data.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The growth-rate threshold at one is undecidable for nonnegative bilinear systems](bilinear-growth-rate-at-most-one-is-undecidable.md)
- [The bilinear growth threshold reduces to convergence](bilinear-growth-threshold-reduces-to-convergence.md)

## Remarks

The source's claims beyond the statement above. For bilinear maps with nonnegative real coefficients, the sequence of growth roots always converges if every seed entry is strictly positive.

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), Section 4, Theorem 3, and Section 5.2, Corollary 1.
