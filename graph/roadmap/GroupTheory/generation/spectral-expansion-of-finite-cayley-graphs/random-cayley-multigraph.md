# Random Cayley multigraph from independent uniform samples

Let $G$ be a finite group and $k$ a positive integer. Draw $g_1,\ldots,g_k$ independently and uniformly from $G$. The random Cayley multigraph is the [permutation multigraph](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graph-operations/permutation-multigraph.md) on $G$ for the family of left translations $h\mapsto g_i h$, indexed by $1\le i\le k$.

Each index contributes two labels, one for $g_i$ and one for $g_i^{-1}$, even for repeated draws or when $g_i=g_i^{-1}$. In terms of the normalized adjacency operator $A$, the convention is

$$
(Af)(h)=\frac{1}{2k}\sum_{i=1}^k\bigl(f(g_i h)+f(g_i^{-1}h)\bigr)
\qquad (f:G\to\mathbb C,\ h\in G).
$$

## Depends on

- [Group](../../group-basics/group.md)
- [Group action](../../permutation-groups/group-actions/group-action.md)
- [Uniform distribution on a finite set](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md)
- [Rotation map of a regular multigraph](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/rotation-map.md)
- [Regular multigraph of a family of permutations](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graph-operations/permutation-multigraph.md)
- [Adjacency matrix of a rotation map](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/adj-matrix.md)
- [Normalized walk](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graph-operations/walk-operator.md)

## Proof depends on

None.

## Sources

- A. Naor, *On the Banach-space-valued Azuma inequality and small-set isoperimetry of Alon–Roichman graphs*, Combin. Probab. Comput. 21(4) (2012), 623–634. Numbering follows the [author’s copy](https://web.math.princeton.edu/~naor/homepage%20files/AR-notes.pdf): §1.2, equation (3) and the definition of $R$ just above it (normalized adjacency), and §4, Lemma 4.1 (sampling law).
