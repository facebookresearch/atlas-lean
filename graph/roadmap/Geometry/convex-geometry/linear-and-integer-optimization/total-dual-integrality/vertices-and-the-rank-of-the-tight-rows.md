# Vertices and the rank of the tight rows

Let $m,n\ge 0$ be integers, $A\in\mathbb R^{m\times n}$ and $b\in\mathbb R^m$. Fix a point $z$ of the polyhedron $P=\{x\in\mathbb R^n:Ax\le b\}$, with componentwise inequalities. Let $A_z$ consist of all the rows $i$ of $A$ for which $(Az)_i=b_i$, keeping all $n$ columns. Then

$$
z\text{ is a vertex of }P \quad\Longleftrightarrow\quad \operatorname{rank}(A_z)=n.
$$

Here a vertex is a point that lies on no open segment between distinct points of $P$. The rank is zero if there are no tight rows or if $n=0$.

## Depends on

- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- A. Schrijver, [*A Course in Combinatorial Optimization*](https://homepages.cwi.nl/~lex/files/dict.pdf), CWI and University of Amsterdam, 23 March 2017, §2.2, definition of a vertex and Theorem 2.2, pp. 25–26.
