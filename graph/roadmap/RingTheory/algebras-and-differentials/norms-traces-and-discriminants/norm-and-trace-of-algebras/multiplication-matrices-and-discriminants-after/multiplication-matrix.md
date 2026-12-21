# Localizing the matrix of multiplication by an algebra element

Let $S$ be a commutative algebra over a commutative ring $R$ with identity, with an $R$-basis $b=(b_i)_{i\in I}$ indexed by a finite set. Let $U$ be a multiplicative subset of $R$. Write $R_U$ for the localization of $R$ at $U$ and $S_U$ for the localization of $S$ at the image of $U$. Write $\lambda:R\to R_U$ and $\sigma:S\to S_U$ for the localization maps, using the induced $R_U$-algebra structure on $S_U$. The induced basis of $S_U$ is $b_U=(\sigma(b_i))_{i\in I}$.

For $a\in S$, let $L_b(a)$ be the matrix whose $j$th column gives the coordinates of $a b_j$ in $b$. Then

$$\lambda\bigl(L_b(a)_{ij}\bigr)=L_{b_U}\bigl(\sigma(a)\bigr)_{ij}\qquad(i,j\in I).$$

The element being multiplied by is the image of $a$; injectivity of the localization maps is not assumed.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, p. 31, for the multiplication matrix (transposed relative to the column convention here) and its determinant in a finite free ring extension. The localization statement is the pinned theorem below.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.map_leftMulMatrix_localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/NormTrace.lean#L49 "Algebra.map_leftMulMatrix_localization").
