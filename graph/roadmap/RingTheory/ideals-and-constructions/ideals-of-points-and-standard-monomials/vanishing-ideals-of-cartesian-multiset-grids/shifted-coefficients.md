# Polynomial coefficients centered at a point

Fix a field $F$, $n\geq1$, $f\in F[x_1,\ldots,x_n]$ and a point $s\in F^n$. For $u\in\mathbb N^n$, let $f_u(s)$ denote the coefficient of $y^u$ in $f(s+y)$, where $y^u=\prod_i y_i^{u_i}$. Equivalently these are the coefficients of the unique finite expansion

$$f(x)=\sum_u f_u(s)\prod_i(x_i-s_i)^{u_i}.$$

The constant coefficient is $f(s)$. The definition uses polynomial translation, without division by factorials.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md), for monomials indexed by exponent vectors.

## Proof depends on

None; this is a definition.

## Expansion

Use substitution by the translated variables and its inverse to identify the monomial coefficients in the two coordinate systems.

## Related results

- [Coeff aeval X add C of total Degree le](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/coeff-aeval-x-add-c-of-total-degree-le.md), for coefficients at the top total degree.

## Sources

- G. Kós and L. Rónyai, [*Alon’s Nullstellensatz for multisets*](https://arxiv.org/pdf/1008.2901v2), arXiv:1008.2901v2 (23 September 2011), §1, equation (1) and the following paragraph, p. 2. Published in *Combinatorica* 32 (2012), 589–605.
