# Acyclicity of a seed from its exchange matrix

Let $\Sigma$ be a BFZ seed with sign-skew-symmetric exchange matrix $B=(b_{ij})$ of size $n$. On vertices $1,\ldots,n$, draw an arrow from $i$ to $j$ when $b_{ij}>0$. The seed is **acyclic** if this directed graph has no directed cycle. The graph in this definition is attached to the chosen seed.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [Acyclic digraph](../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md)

## Proof depends on

None; this page defines the object.

## Expansion

The [ordering criterion for acyclic exchange matrices](ordering-criterion-for-acyclic-exchange-matrices.md) gives an equivalent test using a simultaneous relabeling of the rows and columns. The remaining step is to explain how the signs in an exchange column distinguish the two exchange summands without using the order in which they are written.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.4, Definition 1.14 and the preceding paragraph, p. 6. Published in *Duke Mathematical Journal* 126 (2005), 1–52.
