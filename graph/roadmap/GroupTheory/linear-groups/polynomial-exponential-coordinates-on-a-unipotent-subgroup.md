# Polynomial exponential coordinates on a unipotent subgroup

Let $k$ be a field of characteristic zero. Present a unipotent algebraic
group $G$ over $k$ as a closed subgroup scheme of $U_n$ for some integer
$n\geq 1$. For every commutative $k$-algebra $R$, the group $U_n(R)$
consists of upper triangular matrices over $R$ with all diagonal entries
one. Write $I$ for the identity matrix.

Let $\mathfrak g=\operatorname{Lie}(G)$ be the tangent space at $I$,
viewed inside the strictly upper triangular matrices over $k$. Write
$\mathfrak g_a$ for its additive group scheme. For a strictly upper
triangular matrix $X$ over $R$, the tangent condition is

$$
X\in\mathfrak g_a(R)=R\otimes_k\mathfrak g
\quad\Longleftrightarrow\quad
I+\varepsilon X\in G\bigl(R[\varepsilon]/(\varepsilon^2)\bigr).
$$

The following matrix polynomials restrict to mutually inverse maps,
natural in $R$:

$$
\begin{aligned}
\exp_R:\mathfrak g_a(R)&\longrightarrow G(R), &
X&\longmapsto\sum_{j=0}^{n-1}\frac{X^j}{j!},\\
\log_R:G(R)&\longrightarrow\mathfrak g_a(R), &
Y&\longmapsto\sum_{j=1}^{n-1}\frac{(-1)^{j+1}}{j}(Y-I)^j.
\end{aligned}
$$

In particular $\exp:\mathfrak g_a\to G$ is an isomorphism of
$k$-schemes. This includes algebras $R$ with nilpotents. For $n=1$ the
exponential is $I$ and the empty logarithm sum is zero. No compatibility
with addition is asserted for arbitrary pairs of matrices.

## Depends on

- [Characteristic of a field](../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Group schemes over a base](../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Closed immersion of schemes](../../AlgebraicGeometry/schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)
- [Tangent space at the identity of a group scheme](../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/tangent-space-at-the-identity.md)
- [Lie algebra](../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Tensor product of modules](../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)

## Proof depends on

- [Factorial denominators in the exponential series](../../Analysis/sequences-and-series/power-series/formal-exponential-series/factorial-denominators-in-the-exponential-series.md)
- [Vandermonde determinant](../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)
- [Morphisms into the spectrum of an algebra](../../AlgebraicGeometry/schemes-and-morphisms/group-schemes-and-hopf-algebras/affine-group-schemes-and-hopf-algebras/morphisms-to-the-spectrum-of-an-algebra.md)
- [Yoneda lemma, covariant form](../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md)

## Expansion

Test the logarithm against the tangent equations at the identity and
the exponential against the defining ideal of the subgroup after
arbitrary extension of scalars.

## Related topics

- [Central series of a unipotent group in characteristic zero](central-series-of-a-unipotent-group-in-characteristic-zero.md)

## Sources

The polynomial restriction and inverse statements are derived here.
The reference is for the group, tangent space and exponential conventions.

- J. S. Milne, *Algebraic Groups* (version 2.00, 20 December 2015), <https://www.jmilne.org/math/CourseNotes/iAG200.pdf>: Definition 1.1 (not read; unverified), §12.a, (67) (not read; unverified), and §15.c, p. 258 (not read; unverified).
