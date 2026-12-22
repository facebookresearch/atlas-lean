# Cofactor sum by rooting and centering

For a finite square matrix $A$ over a commutative
ring, choose a row and column index $r$. Remove that row and column and replace each remaining
entry by $A_{ij}-A_{ir}-A_{rj}+A_{rr}$. The determinant of this centered matrix is the sum of
all signed cofactors of $A$. No symmetry, zero diagonal or nonsingularity is required.

## Sources

- Choudhury and Khare, [Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2), for the all-ones shift, and [Definition 2.1, (2.1), p. 5](https://arxiv.org/pdf/2309.08691v1#page=5), for the rooted minor of a graph distance matrix with zero root diagonal. The extra $A_{rr}$ term here comes from subtracting the root row and column of an arbitrary table.
