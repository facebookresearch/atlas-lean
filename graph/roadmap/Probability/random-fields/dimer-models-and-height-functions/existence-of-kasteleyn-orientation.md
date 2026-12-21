# Existence of a Kasteleyn orientation on every finite planar graph

Every finite connected planar embedded simple graph admits at least one Kasteleyn orientation in which every bounded face has an odd number of clockwise-oriented edges.

Let $G = (V, E)$ be a finite connected planar simple graph embedded in $\mathbb{R}^2$ without edge crossings. Then there exists an orientation of the edge set $E$ such that every bounded face $f$ of the planar embedding has an odd number of edges oriented clockwise along its boundary.

Specifically, for any spanning tree $T \subseteq E$ of $G$, the complementary dual edges $T^* := \{e^* : e \in E \setminus T\}$ form a spanning tree of the planar dual graph $G^*$ rooted at the unbounded face; choosing an arbitrary orientation on $T$ and orienting the non-tree edges $E \setminus T$ leaf-first along $T^*$ uniquely forces each edge's direction so that every bounded face has odd clockwise parity.

## Depends on

- [Kasteleyn orientation and Kasteleyn matrix of a planar graph](kasteleyn-orientation-and-matrix.md)
- [Spanning tree](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Proof depends on

- [Kasteleyn orientation and Kasteleyn matrix of a planar graph](kasteleyn-orientation-and-matrix.md)
- [Spanning tree](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Sources

- P. W. Kasteleyn, *Graph theory and crystal physics*, in *Graph Theory and Theoretical Physics*, Academic Press (1967), 43–110, Section 4.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 3.
