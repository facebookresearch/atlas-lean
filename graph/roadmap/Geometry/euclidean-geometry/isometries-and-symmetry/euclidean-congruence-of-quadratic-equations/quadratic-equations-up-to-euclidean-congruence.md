# Euclidean congruence of quadratic equations

Fix $n \in \mathbb N$. Write a real quadratic polynomial on Euclidean $\mathbb R^n$ as $f(x)=\langle Ax,x\rangle+2\langle b,x\rangle+c$, where $A$ is symmetric. Two such **equations** are congruent if $g(x)=\lambda f(Ux+t)$ for some orthogonal $U$, translation vector $t$ and real $\lambda\ne0$. Reflections are allowed; dilations of the space are not. Multiplying the equation by a nonzero scalar is allowed even before changing coordinates.

Let $K=\ker A$, and let $u$ be the orthogonal projection of $b$ onto $K$. A centre is a point $a$ with $Aa=-b$. A centre exists exactly when $u=0$; in that case $c_0=f(a)$ has the same value at every centre. Write $\operatorname{spec}(A)$ for the multiset of all $n$ eigenvalues, including the zeros. Two equations are congruent exactly when they are in the same one of the following three cases and their indicated data agree:

1. **A centre with $c_0\ne0$.** The invariant is $\operatorname{spec}(A/c_0)$, with no remaining choice of scale or sign.
2. **A centre with $c_0=0$.** The invariant is $\operatorname{spec}(A)$ up to multiplication of the whole multiset by one nonzero real number.
3. **No centre.** The invariant is $\operatorname{spec}(A/\|u\|)$ up to reversing the signs of **all** eigenvalues at once. Their magnitudes cannot be rescaled.

## Expansion

Statement prerequisites:

- [Quadratic form of a real square matrix](../../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md)
- [Orthogonal projection onto a complete subspace](../../../../Analysis/hilbert-spaces/of-complete-space.md)

Proof prerequisites:

- [Isometries of Euclidean space are affine](../isometries-of-euclidean-space/isometry-apply-eq-linear-apply-add-map-z.md)
- [Simultaneous diagonalisation by congruence](../../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/simultaneous-diagonalization-pos-def.md)
- [The quadratic form of a symmetric matrix in an orthonormal eigenbasis](../../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/von-neumann-s-trace-inequality/inner-to-euclidean-lin-self-eq-sum.md)

## Sources

- [Batildo Requejo Fernández, *Geometría*, chapter X](https://matematicas.unex.es/~brequejo/GEOMETRIA%20PROYECTIVA%2C%20AFIN%20Y%20EUCLIDEA/CAPITULO%2010.pdf#page=10), Lemma 1.4 and §§2.1, 2.4, 2.6. The table on p. 176 lists the centred zero case first, the centred nonzero case second and the case without a centre third. Its second row sets the value at a centre to $-1$, giving $-A/c_0$ rather than $A/c_0$. Its third row uses a linear coefficient of magnitude one rather than two, so its quadratic coefficients are half ours, up to the same common sign.
- [Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*, Definition 3.11, p. 99](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=99), takes equations up to nonzero scalar. [Theorem 3.15, pp. 108–109](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=108), gives the three families of representatives; uniqueness requires the identifications above.

The sources treat $n \ge 1$ and nonzero matrices; the remaining cases are derived here.
