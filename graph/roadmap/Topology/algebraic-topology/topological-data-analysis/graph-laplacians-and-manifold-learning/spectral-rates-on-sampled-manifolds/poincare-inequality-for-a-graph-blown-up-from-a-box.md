# Poincaré inequality for a weighted graph blown up from a box

Let $m\ge1$ and $L\ge1$ be integers, let $1\le L_i\le L$ for $1\le i\le m$, and let $G=\prod_{i=1}^m\{1,\dots,L_i\}$. Two points of $G$ are *adjacent* if they differ in exactly one coordinate, and there by one.

Let $V$ be a finite set, partitioned into sets $V_\kappa$ for $\kappa\in G$, with $0<n_-\le|V_\kappa|\le n_+$ for all $\kappa$ and real numbers $n_-,n_+$. Let $w_{ij}=w_{ji}\ge0$ be weights for $i,j\in V$ such that $w_{ij}\ge w_0>0$ whenever $i\ne j$ lie in the same set $V_\kappa$, or in two sets $V_\kappa,V_{\kappa'}$ with adjacent $\kappa,\kappa'$.

Then for every $u:V\to\mathbb R$ with mean $\bar u=|V|^{-1}\sum_{i\in V}u_i$,

$$
\sum_{i\in V}(u_i-\bar u)^2\le\frac{n_+L^2}{n_-^2w_0}\sum_{\{i,j\}\subseteq V}w_{ij}(u_i-u_j)^2,
$$

where the last sum is over the unordered pairs of distinct elements. It is the [Laplacian quadratic form](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/dot-product-mul-vec-laplacian.md) of the weighted graph.

## Depends on

- [Laplacian quadratic form](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/dot-product-mul-vec-laplacian.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for sums along paths and for means over blocks

## Expansion

A good expansion first proves the inequality for functions on $G$ itself, with the constant $L^2/4$, by adding one coordinate at a time. Then it compares $u$ with its means over the sets $V_\kappa$.

## Sources

- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92, AMS, 1997, Ch. 1, §1.2, <https://doi.org/10.1090/cbms/092>: background for the Dirichlet sum of a graph.

The inequality with this constant and its proof are derived here.
