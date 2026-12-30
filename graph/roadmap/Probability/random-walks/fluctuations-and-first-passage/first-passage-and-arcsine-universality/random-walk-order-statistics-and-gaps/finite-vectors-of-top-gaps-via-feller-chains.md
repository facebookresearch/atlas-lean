# Finite vectors of top gaps via Feller chains

Let $S$ be a real random walk starting at $S_0=0$ with independent, identically distributed increments. Assume it oscillates: almost surely $\limsup_{j\to\infty}S_j=+\infty$ and $\liminf_{j\to\infty}S_j=-\infty$. Let $S^\uparrow,S^\downarrow$ be its upward and downward Feller chains. Form the multiset of positions from $(-S_j^\downarrow)_{j\ge0}$ and $(S_j^\uparrow)_{j\ge1}$. Its nondecreasing enumeration $0=W_0\le W_1\le\cdots$ exists almost surely: both reflected-downward and upward sequences have finite entries and tend to $+\infty$. Count repeated values with multiplicity. Exactly one of the two time-zero entries is included; zeros at positive chain indices, if any, are retained.

For each integer $n\ge1$, let $M_{0,n}\le\cdots\le M_{n,n}$ be the sorted positions $S_0,\ldots,S_n$, counted with multiplicity. For every fixed integer $K\ge1$ the laws on $\mathbb R^K$ satisfy

$$
\bigl(M_{n-k+1,n}-M_{n-k,n}\bigr)_{k=1}^K\ \xrightarrow[n\to\infty]{\mathrm{TV}}\ \bigl(W_k-W_{k-1}\bigr)_{k=1}^K,
$$

where $n\ge K$ and the arrow denotes convergence of laws in total variation. No continuity or moment assumption on the increments is required.

## Proof sketch

The centered bottom ranks converge jointly in total variation to the ranks of the multiset. Taking consecutive differences is a Borel map and cannot increase total variation. To pass from bottom gaps to top gaps in the stated order, reverse the increments: the positions $S_n-S_{n-j}$ for $0\le j\le n$ have the same joint law as $S_0,\ldots,S_n$. Reflection about $S_n$ interchanges the two ordered lists of gaps, even when positions are tied.

## Depends on

- [Feller chains from sign-selected increments](feller-chains-from-sign-selected-increments.md)
- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Feller chains from sign-selected increments](feller-chains-from-sign-selected-increments.md) — the two finite chain segments in the decomposition at the minimum.
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) — contraction under a measurable map.

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/pdf/2007.13991v2), authors' version: Theorem 1.1(i), Eqs. (1.4)–(1.5), p. 2; Eq. (1.7) and Proposition 1.2(i), Eq. (1.8), p. 3; Lemma 2.2(ii), p. 7, for transience; and §3.1, Eqs. (3.1)–(3.4), pp. 9–10, for the coupling of the centered ranks.
