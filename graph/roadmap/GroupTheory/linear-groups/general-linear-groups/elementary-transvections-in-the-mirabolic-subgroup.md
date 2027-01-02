# Elementary transvections in the mirabolic subgroup

Let $R$ be a commutative ring with identity and $n\ge2$. Consider three subgroups of $\mathrm{GL}_n(R)$:

- the mirabolic subgroup $P_n(R)$, the invertible matrices whose last row is $(0,\dots,0,1)$;
- its transpose ${}^tP_n(R)$, the invertible matrices whose last column is ${}^t(0,\dots,0,1)$;
- the group $Q_n(R)$ of the invertible matrices whose first row is $(1,0,\dots,0)$.

Let $w_n$ be the permutation matrix with ones on the antidiagonal, and let $e_{ij}$ be the matrix unit with $1$ in position $(i,j)$ and $0$ elsewhere.

1. $w_nP_n(R)w_n^{-1}=Q_n(R)$.
2. For $i\ne j$ and $a\in R$ with $a\ne0$, the matrix $1+ae_{ij}$ lies in $P_n(R)$ if and only if $i\ne n$, in ${}^tP_n(R)$ if and only if $j\ne n$, and in $Q_n(R)$ if and only if $i\ne1$.
3. So $P_n(R)\cup{}^tP_n(R)$ contains every matrix $1+ae_{ij}$ with $i\ne j$ and $a\in R$, and so does $P_n(R)\cup Q_n(R)$.
4. For every unit $a$ of $R$ the group $P_n(R)$ contains a matrix of determinant $a$, for example $\operatorname{diag}(a,1,\dots,1)$.

## Depends on

- [Elementary transvection](../double-commutators-of-transvections/is-elementary-transvection.md)
- [Inverse of a square matrix](../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant

## Proof depends on

- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for $\det\operatorname{diag}(a,1,\dots,1)=a$
- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md), as the three subgroups are the stabilizers of a standard row or column vector
- For $i\ne j$ the matrix units satisfy $e_{ij}^2=0$ (`Matrix.single_mul_single_of_ne` in Mathlib).

## Expansion

Compare the definition of $P_n$ and the use of its transpose with the article of Cogdell and Piatetski-Shapiro cited below.

## Sources

- J. W. Cogdell and I. I. Piatetski-Shapiro, *Converse theorems for $\mathrm{GL}_n$*, Publications Mathématiques de l'IHÉS 79 (1994), 157–214, Section 3, p. 168 (not read; unverified): background, for the mirabolic subgroup and its transpose over a field.
- The statement in this form and its proof are derived here.
