# The exchange product around a cycle reduces to proper subsets

Let $\Sigma$ be a BFZ seed over $D=\mathbb Z[\mathbb P]$ with exchange pairs $(x_j,x'_j)$ for $1\le j\le n$. In its exchange digraph, where $i\to j$ means $b_{ij}>0$, let $i_1\to\cdots\to i_\ell\to i_1$ be a directed cycle with $3\le\ell\le n$ and pairwise distinct indices in $\{1,\ldots,n\}$. Write $C=\{i_1,\ldots,i_\ell\}$. There exist polynomials $f_K\in D[x_1,\ldots,x_n]$, one for each proper subset $K$ of $C$, such that in the seed's ambient field

$$
\prod_{i\in C}x'_i=\sum_{K\subsetneq C}f_K\prod_{k\in K}x'_k,
$$

where the empty product is $1$.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [Acyclicity of a seed from its exchange matrix](acyclic-seed.md)

## Proof depends on

- [An alternating product identity on a cycle](cyclic-product-cancellation.md)

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, "Cluster algebras III: Upper bounds and double Bruhat cells", Duke Mathematical Journal 126 (2005), 1–52; arXiv:math/0305434v3, §5, Proposition 5.1, (5.5), pp. 29–30.
