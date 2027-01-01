# Independence over Laurent coefficients from distinct constant terms in the coefficient variables

Let $x_1,\ldots,x_n,y_1,\ldots,y_m$ be independent indeterminates and put $R=\mathbb Z[y_1^{\pm1},\ldots,y_m^{\pm1}]$. Consider an arbitrary family $(F_i)_{i\in I}$ in $R[x_1^{\pm1},\ldots,x_n^{\pm1}]$. Suppose that for each $i$ there is a Laurent monomial $y^{d_i}$ with $d_i\in\mathbb Z^m$ such that

$$
y^{d_i}F_i\in\mathbb Z[x_1^{\pm1},\ldots,x_n^{\pm1}][y_1,\ldots,y_m],\qquad
(y^{d_i}F_i)|_{y=0}=x^{g_i}
$$

for some $g_i\in\mathbb Z^n$. If the $g_i$ are pairwise distinct, then $(F_i)_{i\in I}$ is linearly independent over $R$. The specialization is made only on the indicated polynomials in the $y$ variables, not on the Laurent coefficient ring.

## Depends on

- [Laurent polynomials in the initial cluster](../seed-mutation-and-the-laurent-phenomenon/laurent-subalgebra.md) provides the integer-exponent convention, here with a second set of indeterminates for coefficients.
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- A Laurent polynomial is a finite sum of monomials with unique coefficients. Multiplication by a monomial shifts every exponent by the same vector.
- Total degree in the coefficient variables adds when monomials are multiplied.
- Rescaling each member of a family by a unit preserves linear independence over the ring.

## Expansion

Check the leading-term convention in the source. Clear negative coefficient exponents in a finite relation before comparing the terms of least total degree in the coefficient variables.

## Sources

- G. Musiker, R. Schiffler and L. Williams, *Bases for cluster algebras from surfaces*, DOI 10.1112/S0010437X12000450, for the surface setting.
