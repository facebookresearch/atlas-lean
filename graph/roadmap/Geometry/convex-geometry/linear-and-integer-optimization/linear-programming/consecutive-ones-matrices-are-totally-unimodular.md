# Consecutive-ones matrices are totally unimodular

Let $A$ be a finite $0/1$ matrix. Suppose a single ordering of its rows makes the ones in each column a consecutive block, possibly empty. Equivalently, the transpose of $A$ has the consecutive ones property. Then $A$ is totally unimodular: every square submatrix has determinant $-1$, $0$ or $1$. This includes matrices with no rows or no columns.

## Depends on

- [The consecutive ones property](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/consecutive-ones-matrix-augmentation/has-consecutive-ones.md)

## Proof depends on

- [Ghouila–Houri equicoloring criterion](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/ghouila-houri-total-unimodularity-criterion.md)

## Expansion

The remaining proof prerequisite is a signing of any subset of a finite linear order by $-1$ and $1$ whose sum on the intersection of that subset with each interval is $-1$, $0$ or $1$.

## Sources

- C. Berge, *Graphs and Hypergraphs*, North-Holland, 1973, as cited in F. Bouchez, A. Darte and F. Rastello, "On the complexity of spill everywhere under SSA form", *Proceedings of the 2007 ACM SIGPLAN/SIGBED Conference on Languages, Compilers, and Tools for Embedded Systems (LCTES 2007)*, ACM, 2007, pp. 103–112, doi:10.1145/1254766.1254782, Section 3, proof of Theorem 2 (not read; unverified).
