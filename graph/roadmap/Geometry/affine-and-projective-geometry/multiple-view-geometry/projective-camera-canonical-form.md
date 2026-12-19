# A world coordinate change puts a projective camera in canonical form

**Lemma (Hartley–Zisserman, Section 9.5.1, p. 254).** Let $P$ be a real $3\times 4$ projective camera matrix of rank $3$. There is an invertible real $4\times 4$ matrix $H$ such that $PH=[I_3\mid 0]$, where $I_3$ is the $3\times 3$ identity and $0$ is a zero column.

**Proof.** Extend the three independent rows of $P$ to a basis of the real row vectors of length four. Let $P_*$ be the matrix with those four rows in that order and put $H=P_*^{-1}$. The first three rows of $P_*H=I_4$ are $PH$, so $PH=[I_3\mid 0]$.

## Depends on

- [Projective camera and its centre](fundamental-matrix.md): the camera is represented by a real $3\times4$ matrix of rank three, up to scale.
- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Extending a basis by one vector](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/extending-a-finite-basis-by-one-vector/prepending-a-vector-to-a-submodule-basis.md): the three independent rows form a [basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md) of their span. Choose a fourth row outside that span; it spans the one-dimensional quotient. Put this new row last by reordering the extended basis (`Module.Basis.extend`).
- [Linear independence of the basis rows](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) and [the invertible full-rank minor criterion](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/exists-is-unit-det-submatrix-of-rank-eq.md): the square basis matrix has rank four, so the minor uses every row and column. Equivalently use `Matrix.linearIndependent_row_iff_isUnit` over the reals.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685). [Chapter 9, authors’ copy](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.5.1, “Canonical form of camera matrices,” p. 254.
