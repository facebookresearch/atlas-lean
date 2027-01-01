# The growth-rate threshold at one is undecidable for nonnegative bilinear systems

Let $S=(\ast,s)$ be a bilinear system of positive integer dimension $d$, with bilinear map $\ast:\mathbb{R}^d\times\mathbb{R}^d\to\mathbb{R}^d$ and seed $s\in\mathbb{R}^d$. Assume that the coefficients of $\ast$ in the standard coordinate bases and all entries of $s$ are nonnegative rationals. For every integer $n\ge1$, let $g_S(n)$ be the maximum coordinate attained over all binary bracketings of $n$ copies of $s$ evaluated using $\ast$. For $n=1$ the only value is $s$. Write $\lambda_S=\limsup_{n\to\infty}g_S(n)^{1/n}$.

There is no algorithm that, given $d$ and all the coefficients and seed entries as integer numerators and positive integer denominators, halts on every such input and correctly decides whether $\lambda_S\le1$.

## Depends on

- [Bilinear systems, their combinations, and their growth rate](bilinear-systems-growth-rate.md)
- [Rational Data](rational-data.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The joint spectral radius threshold at one is undecidable](joint-spectral-radius-at-most-one-is-undecidable.md)

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), Section 2, Theorem 1 (attributed to Matthieu Rosenfeld) and its proof, especially equations (3) and (4).
