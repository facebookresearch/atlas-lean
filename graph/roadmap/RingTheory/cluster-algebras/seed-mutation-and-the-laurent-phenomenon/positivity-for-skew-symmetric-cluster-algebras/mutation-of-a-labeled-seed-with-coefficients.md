# Mutation of a labeled seed with coefficients

Let $(\mathbf x,\mathbf y,B)$ and $(\mathbf x',\mathbf y',B')$ be labeled seeds of the same positive rank $N$ over the same coefficient semifield $\mathbb P$, in the same field $\mathcal F$ with the same scalar embedding. Write $B=(b_{ij})$ and $[a]_+=\max(a,0)$ for an integer $a$.

The second seed is the **mutation** of the first in direction $k\in\{1,\ldots,N\}$ if the following three conditions hold:

1. The exchange matrix is $B'=\mu_k(B)$, the matrix mutation in direction $k$.
2. The coefficient tuple uses row $k$ of $B$, with products and integer powers in $\mathbb P$:

    $$
    y'_j=\begin{cases}
    y_k^{-1} & j=k,\\
    y_j y_k^{[b_{kj}]_+}(y_k\oplus 1)^{-b_{kj}} & j\ne k.
    \end{cases}
    $$

3. The cluster has $x'_i=x_i$ for $i\ne k$. Its replacement at $k$ uses column $k$ of $B$:

    $$
    x'_k=\frac{[y_k]\prod_{i=1}^N x_i^{[b_{ik}]_+}+\prod_{i=1}^N x_i^{[-b_{ik}]_+}}
    {[y_k\oplus 1]x_k}.
    $$

Here $[y]$ denotes the image in $\mathcal F$ of the group-ring monomial indexed by $y\in\mathbb P$. The numerator adds two terms in $\mathcal F$. In the denominator, first form $y_k\oplus 1$ in the semifield and then take its monomial.

## Depends on

- [Labeled seed data over a coefficient semifield](labeled-seed-data-over-a-coefficient-semifield.md)
- [Matrix mutation](../matrix-mutation.md)

## Proof depends on

None.

## Related results

- [Seed mutation without frozen variables](../seed-mutation.md) uses the coefficient-free exchange relation.
- [One-step cluster exchanges over a coefficient group ring](../../upper-and-lower-bounds-for-acyclic-cluster-algeb/one-step-exchanges.md) specifies the adjacent cluster without updating a coefficient tuple.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://doi.org/10.4007/annals.2015.182.1.2), *Ann. of Math.* (2) **182** (2015), no. 1, 73–125. Locators refer to [arXiv:1306.2415v3](https://arxiv.org/pdf/1306.2415v3) (11 October 2014), §2, Definitions 2.1–2.4, pp. 4–5, in particular equations (2)–(4) for mutation (not read; unverified).
