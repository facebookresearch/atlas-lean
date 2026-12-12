# An odometer that is everywhere at least one is infinite

For a [sandpile configuration on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md), if the odometer satisfies $N(v) \ge 1$ for every vertex $v \in \mathbb{Z}^3$, then $N(v) = \infty$ for every vertex $v$: every vertex topples infinitely often.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

- [Least action principle for sandpiles on ℤ³](least-action-principle-for-sandpiles-on-z3.md)

## Proof sketch

By the [least action principle](least-action-principle-for-sandpiles-on-z3.md), if the odometer is finite it is the smallest nonnegative integer function $f$ with $S_0(v) + \nabla^2 f(v) < 6$ for every $v$, where $\nabla^2 f(v) = \sum_{w \sim v} (f(w) - f(v))$, and it satisfies this inequality itself; if no such $f$ exists, $N \equiv \infty$. If $N$ were finite with $N \ge 1$, then $f = N - 1 \ge 0$ would satisfy the same inequality, since the Laplacian of a constant is $0$, contradicting minimality.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); numbering of arXiv:1508.00161v2: Appendix A.3, Lemma 10 and its proof (stated there for any undirected graph; here on $\mathbb{Z}^3$), with Lemma 8 of Appendix A.2.
