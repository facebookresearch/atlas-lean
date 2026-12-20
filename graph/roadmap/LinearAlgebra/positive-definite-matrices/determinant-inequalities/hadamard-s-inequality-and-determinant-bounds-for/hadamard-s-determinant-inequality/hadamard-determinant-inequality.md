# Hadamard's determinant inequality

For every natural number $n$ and every $n \times n$
complex matrix $A = (a_{ij})$,

$$|\det A| \le \prod_{i=1}^{n} \Big( \sum_{j=1}^{n} |a_{ij}|^2 \Big)^{1/2},$$

that is, the absolute value of the determinant of $A$ is at most the product of the Euclidean
lengths of its rows.

## Equality when a row can vanish

Equality holds exactly when some row is zero or the rows are pairwise orthogonal for the Hermitian inner product; a pairwise orthogonal family of nonzero rows is linearly independent.

If a row is zero, both sides vanish. For example, the rows $(0,e_1,e_1)$ in dimension three attain equality without being pairwise orthogonal. If all rows are nonzero but dependent, the determinant vanishes and the product of row lengths is positive. For $n=0$ the determinant and the empty product are both $1$, and pairwise orthogonality is vacuous.

Now suppose the rows $r_i$ are independent. Let $p_i$ be the Hermitian orthogonal projection of $r_i$ onto the span of the preceding rows, and let $u_i=r_i-p_i$. This Gram–Schmidt step subtracts a linear combination of preceding rows, so the matrix $U$ with rows $u_i$ has the same determinant as $A$. The $u_i$ are pairwise orthogonal, hence $UU^*$ is diagonal with entries $\|u_i\|^2$. Taking determinants and nonnegative square roots gives $|\det A|=\prod_i\|u_i\|$. By Pythagoras, $\|r_i\|^2=\|u_i\|^2+\|p_i\|^2$. Since all the lengths $\|u_i\|$ are positive, the two products of lengths agree if and only if every $p_i$ is zero, that is, if and only if the original rows are pairwise orthogonal.

Write a Hermitian positive semidefinite matrix as $G=AA^*$. Then $\det G=|\det A|^2$, its diagonal entries are the squared row lengths, and its off-diagonal entries are the Hermitian row pairings. Thus $\det G=\prod_i G_{ii}$ exactly when $G$ is diagonal or has a zero diagonal entry. A zero $G_{ii}$ makes the $i$-th row of $A$ zero and hence the entire $i$-th row and column of $G$ zero.

## Sources

- J. Hadamard, Résolution d'une question relative aux déterminants, Bulletin des Sciences Mathématiques 17 (1893), 240–246.
- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne* (2025–26), [§1.11, p. 49](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=49), [Exercise E.9, p. 38](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=38) and [its answer, pp. 63–64](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=63), and [Exercise E.54, p. 142](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=142) and [its answer, p. 153](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=153). The remark after Proposition 1.25 in §1.11 states the orthogonality-only equality criterion for all tuples in an oriented real Euclidean space; it omits the zero-vector alternative. The answer to E.9 needs the zero-diagonal alternative on the semidefinite boundary. E.54 concerns columns of an invertible complex matrix.
