# Monomials in a multivariate polynomial ring

Let $R$ be a commutative semiring with identity and let $S$ be any set of variables.
For a finitely supported exponent vector $a:S\to\mathbb N$, the **monomial map** at
$a$ is the $R$-linear map

$$
R \longrightarrow R[x_i : i\in S],\qquad c \longmapsto c x^a.
$$

The polynomial $c x^a$ has coefficient $c$ at $a$ and zero at every other exponent
vector. The image of $1$ is the **coefficient-one monomial**
$x^a=\prod_{i\in\operatorname{supp}(a)}x_i^{a(i)}$, where the support consists of
the indices with $a(i)\ne 0$ and the empty product is $1$.

## Sources

- Mathlib: [MvPolynomial.monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L90 "MvPolynomial.monomial") for the linear map and [MvPolynomial.monomial_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L303 "MvPolynomial.monomial_eq") for the product notation.
