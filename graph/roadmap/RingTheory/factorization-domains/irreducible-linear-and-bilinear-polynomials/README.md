# Irreducible linear and bilinear polynomials

Let $R$ be a commutative integral domain. Take two disjoint families of indeterminates $(X_i)_{i\in I}$ and $(Y_i)_{i\in I}$, and a finitely supported family $(c_i)_{i\in I}$ in $R$. Suppose at least two distinct indices have nonzero coefficients and every common divisor in $R$ of all the $c_i$ is a unit. Then

$$\sum_{i\in\operatorname{supp}(c)}c_iX_iY_i\quad\text{is irreducible in }R[X_i,Y_i:i\in I].$$

This statement uses two copies of the variable set, not the specialization $Y_i=X_i$.

## Idea

Viewing the expression as linear in one group of variables limits the possible factors. Distinct variable supports and the coefficients then control whether a nontrivial factorization is possible.

Related reading: [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md), [Primitive polynomial](../factorization-in-polynomial-rings/primitive-polynomial.md).

## Statements

- [Irreducibility of a sum of paired-variable products](irreducible-paired-variable-forms.md)
- [An irreducibility test for a polynomial linear in one variable](linear-in-one-variable.md)
- [A primitive polynomial of total degree one is irreducible](total-degree-one.md)
- [The linear form attached to a coefficient family](linear-form-from-coefficients.md)
- [Irreducibility of a homogeneous linear form](irreducible-linear-forms.md)
- [Irreducibility from disjoint variable sets of monomials](separate-variable-supports.md)
- [The polynomial formed from paired variables](paired-variable-polynomial.md)

## Sources

- [*Factorization in Polynomial Rings*](https://www.math.columbia.edu/~khovanov/MA2_2022/files/05_polyfactor.pdf), Columbia course notes, PDF of 13 February 2019, Example 2.10, p. 8, for degree one in a polynomial ring in one variable over a field.
- The example $xy-zw$ over the complex numbers is posed as an exercise in the [University of Michigan determinant handout](https://public.websites.umich.edu/~brgould/det.pdf), PDF of 17 February 2018, opening problem and its solution, p. 1.
