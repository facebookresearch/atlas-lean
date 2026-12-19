# Totally unimodular systems have integral vertices

Let $m,n\ge 0$ be integers, let $A\in\mathbb R^{m\times n}$ be totally unimodular (every square submatrix has determinant $0$, $1$ or $-1$), and let $b\in\mathbb Z^m$. Write

$$
P=\{x\in\mathbb R^n:Ax\le b\},
$$

with inequalities taken componentwise. The variables have no sign restrictions.

1. Every vertex of $P$ belongs to $\mathbb Z^n$. Here a vertex is a point of $P$ that lies on no open segment between distinct points of $P$. This assertion is vacuous if $P$ has no vertices.
2. For any $c\in\mathbb R^n$, if $P$ is nonempty and $c^{\mathsf T}x$ is bounded above on $P$, some $x^*\in P\cap\mathbb Z^n$ attains the maximum. This holds even when $P$ has no vertices. It does not require every maximizer to be integral.
3. Under the same feasibility and boundedness hypotheses, if $c\in\mathbb Z^n$, there is also an integral dual minimizer $y^*\in\mathbb Z^m$ with $y^*\ge 0$ and $A^{\mathsf T}y^*=c$, and

    $$
    \max_{x\in P} c^{\mathsf T}x
    = c^{\mathsf T}x^* = b^{\mathsf T}y^*
    = \min\{b^{\mathsf T}y:y\in\mathbb R^m,\ y\ge 0,\ A^{\mathsf T}y=c\}.
    $$

Nonnegativity constraints $x\ge 0$ are covered by appending the rows of $-I_n$ to $A$ and $n$ zeros to $b$, using the augmented system throughout.

## Depends on

- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Totally unimodular matrix](totally-unimodular-matrix.md)
- [Mixed primal feasible region](../mixed-form-duality/mixed-primal.md): all rows are inequalities and all variables are free.
- [Mixed dual feasible region](../mixed-form-duality/mixed-dual.md): nonnegative multipliers and column equalities.

## Proof depends on

- [Vertices and the rank of the tight rows](vertices-and-the-rank-of-the-tight-rows.md)
- [A matrix of rank $k$ has an invertible $k\times k$ submatrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/exists-is-unit-det-submatrix-of-rank-eq.md)
- [Totally unimodular systems have integer solutions](../../../../LinearAlgebra/special-matrices/exists-int-vec.md)
- [Farkas' lemma for equations](../linear-programming/duality-and-certificates/exists-nonneg-mul-vec-eq-iff.md)
- [Strong LP duality in mixed form](../mixed-form-duality/mixed-strong-duality.md): attainment on both sides once both feasible sets are nonempty.
- [Adjoining signed coordinate rows preserves total unimodularity](adjoining-signed-coordinate-rows.md)
- [Optimal vertices of linear programs](../linear-programming/simplex-algorithm.md)
- [Total unimodularity of the dual constraint matrix](dual-constraint-matrix.md)

## Related topics

- [Nonnegativity as extra rows of an inequality system](../linear-programming/nonnegative-and-free-variables-in-linear-program/feasible-eq-stacked.md)
- [Total unimodularity of directed and bipartite incidence matrices](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/bipartite-and-directed-incidence-total-unimodularity.md)

## Sources

- A. Schrijver, [*A Course in Combinatorial Optimization*](https://homepages.cwi.nl/~lex/files/dict.pdf), CWI and University of Amsterdam, 23 March 2017, §8.2, Theorem 8.1 and Corollaries 8.1a–8.1b, pp. 134–135, including (13)–(17); §2.3, Theorem 2.5 and Corollary 2.5b, pp. 31–32; §2.4, Lemma 2.1 and Theorem 2.6, pp. 34–35.
